// fine ROOTS PREFIX < dump-v2
//
// Closes the reference graph of a version-2 dump from the given roots, counting an argument only when the
// parameter, structure field or local variable it feeds is used.  ROOTS holds lines "R cid" (a root) and
// "X cid c1 c2 ..." (constants that count as referenced once cid is used).
// Writes PREFIX.fine.bin (one byte per constant, 1 = used), PREFIX.keys.tsv (parameters and fields that are
// supplied but never used: lines and count of declarations that only serve them, kind, owner, name, call
// sites, graph nodes, owner module, owner first line) and PREFIX.keydeps.tsv (those declarations by name).
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <unordered_map>
#include <vector>
typedef uint32_t u32;
typedef uint64_t u64;
static const u32 NONE = 0xFFFFFFFFu, FLAG = 0x80000000u;

struct KeyTab {
  std::vector<u64> k; std::vector<u32> v; std::vector<u64> rev; int bits;
  explicit KeyTab(int b) : k(1ull << b, 0), v(1ull << b, 0), bits(b) {}
  u32 get(u64 key) {
    u64 kk = key + 1, mask = (1ull << bits) - 1, h = (kk * 0x9E3779B97F4A7C15ull) >> (64 - bits);
    while (k[h] && k[h] != kk) h = (h + 1) & mask;
    if (!k[h]) {
      if (rev.size() > (mask >> 1) + (mask >> 2)) { fprintf(stderr, "key table full\n"); exit(3); }
      k[h] = kk; v[h] = (u32)rev.size(); rev.push_back(key);
    }
    return v[h];
  }
};

static inline u64 rdnum(const char *&p) {
  u64 v = 0;
  while (*p >= '0' && *p <= '9') { v = v * 10 + (u64)(*p - '0'); p++; }
  return v;
}

struct St { u32 ind, ctor, nparams, nfields; std::vector<std::string> names; };

int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: fine ROOTS PREFIX < dump\n"); return 2; }
  size_t resN = argc > 3 ? strtoull(argv[3], nullptr, 10) : 207000000ull;
  size_t resE = argc > 4 ? strtoull(argv[4], nullptr, 10) : 459000000ull;
  size_t resR = argc > 5 ? strtoull(argv[5], nullptr, 10) : 287000000ull;
  std::vector<std::string> name; std::vector<char> kind; std::vector<u32> cmod, r0, r1, cnode;
  std::vector<std::vector<std::string>> pnames;
  std::unordered_map<u32, std::string> mods; std::unordered_map<u32, St> structs;
  std::vector<u32> ru_ptr, edg_ptr, ru, edg_key, edg_ch;
  ru_ptr.reserve(resN); edg_ptr.reserve(resN); ru.reserve(resR); edg_key.reserve(resE); edg_ch.reserve(resE);
  KeyTab keys(26);
  std::vector<u32> loc, cur_ids;
  char *line = nullptr; size_t cap = 0; ssize_t n;
  long cur = -1; size_t const_edge0 = 0; bool have_node = false;
  auto key_of = [&](const char *&p) -> u64 {
    char t = *p++;
    if (t == 'f') return rdnum(p) << 2;
    if (t == 'p') { u64 c = rdnum(p); p++; u64 j = rdnum(p); return ((c << 16 | j) << 2) | 1; }
    u64 l = rdnum(p); return (((u64)cur << 32 | l) << 2) | 2;
  };
  auto new_node = [&](u32 id) {
    if (id >= loc.size()) loc.resize((size_t)id + 1, NONE);
    loc[id] = (u32)ru_ptr.size(); cur_ids.push_back(id);
    ru_ptr.push_back((u32)ru.size()); edg_ptr.push_back((u32)edg_key.size()); have_node = true;
  };
  auto flush = [&]() {
    if (cur < 0) return;
    if (!have_node) new_node(0);
    for (size_t e = const_edge0; e < edg_ch.size(); e++) { u32 c = edg_ch[e]; edg_ch[e] = c < loc.size() ? loc[c] : NONE; }
    for (u32 id : cur_ids) loc[id] = NONE;
    cur_ids.clear();
  };
  u64 nlines = 0;
  while ((n = getline(&line, &cap, stdin)) > 0) {
    if (line[n - 1] == '\n') line[--n] = 0;
    char t = line[0]; nlines++;
    if (t == 'r') {
      const char *p = line + 1;
      for (;;) {
        while (*p == ' ') p++;
        if (*p < '0' || *p > '9') break;
        ru.push_back((u32)rdnum(p));
      }
      if (*p == '|') p++;
      for (;;) {
        while (*p == ' ') p++;
        if (!*p) break;
        ru.push_back(keys.get(key_of(p)) | FLAG);
      }
    } else if (t == 'E') {
      const char *p = line + 2; u64 k = key_of(p);
      while (*p == ' ') p++;
      edg_key.push_back(keys.get(k)); edg_ch.push_back((u32)rdnum(p));
    } else if (t == 'N') {
      const char *p = line + 2; new_node((u32)rdnum(p));
    } else if (t == 'C') {
      flush();
      const char *p = line + 2; u64 id = rdnum(p); p++;
      if (id != name.size()) { fprintf(stderr, "constant ids out of order at %s\n", line); return 3; }
      kind.push_back(*p); while (*p != ' ') p++; p++;
      cmod.push_back((u32)rdnum(p)); p++; r0.push_back((u32)rdnum(p)); p++; r1.push_back((u32)rdnum(p)); p++;
      name.emplace_back(p); pnames.emplace_back();
      cur = (long)id; cnode.push_back((u32)ru_ptr.size()); const_edge0 = edg_ch.size(); have_node = false;
    } else if (t == 'P') {
      char *save = nullptr; char *tok = strtok_r(line + 2, " ", &save); tok = strtok_r(nullptr, " ", &save);
      for (; tok; tok = strtok_r(nullptr, " ", &save)) pnames.back().emplace_back(tok);
    } else if (t == 'M') {
      const char *p = line + 2; u32 i = (u32)rdnum(p); p++; mods[i] = p;
    } else if (t == 'S') {
      const char *p = line + 2; u32 sid = (u32)rdnum(p); p++; St s;
      s.ind = (u32)rdnum(p); p++; s.ctor = (u32)rdnum(p); p++; s.nparams = (u32)rdnum(p); p++; s.nfields = (u32)rdnum(p);
      while (*p == ' ') { p++; const char *q = p; while (*p && *p != ' ') p++; s.names.emplace_back(q, p - q); }
      structs[sid] = s;
    }
  }
  flush();
  u32 N = (u32)name.size(), NN = (u32)ru_ptr.size();
  cnode.push_back(NN); ru_ptr.push_back((u32)ru.size()); edg_ptr.push_back((u32)edg_key.size());
  u32 K = (u32)keys.rev.size();
  fprintf(stderr, "%llu lines, %u constants, %u nodes, %zu refs+uses, %zu edges, %u keys\n",
          (unsigned long long)nlines, N, NN, ru.size(), edg_key.size(), K);
  { std::vector<u64>().swap(keys.k); std::vector<u32>().swap(keys.v); std::vector<u32>().swap(loc); }

  std::vector<std::vector<u32>> extra(N); std::vector<u32> roots;
  {
    FILE *f = fopen(argv[1], "r"); if (!f) { perror(argv[1]); return 2; }
    while ((n = getline(&line, &cap, f)) > 0) {
      const char *p = line + 2; u32 c = (u32)rdnum(p);
      if (c >= N) continue;
      if (line[0] == 'R') roots.push_back(c);
      else if (line[0] == 'X') for (;;) { while (*p == ' ') p++; if (*p < '0' || *p > '9') break; u32 x = (u32)rdnum(p); if (x < N) extra[c].push_back(x); }
    }
    fclose(f);
  }
  std::vector<uint8_t> fine(N, 0), liveN(NN, 0), klive(K, 0);
  std::vector<u32> st, cw; std::vector<u64> pending;
  auto fine_const = [&](u32 r) {
    if (fine[r]) return;
    cw.push_back(r); fine[r] = 1;
    while (!cw.empty()) {
      u32 c = cw.back(); cw.pop_back(); st.push_back(cnode[c]);
      for (u32 x : extra[c]) if (!fine[x]) { fine[x] = 1; cw.push_back(x); }
    }
  };
  for (u32 r : roots) fine_const(r);
  u64 newkeys = 0, rounds = 0, maxpend = 0;
  for (;;) {
    while (!st.empty()) {
      u32 t = st.back(); st.pop_back();
      if (t & FLAG) {
        u32 g = t & ~FLAG;
        for (u32 i = edg_ptr[g]; i < edg_ptr[g + 1]; i++) {
          u32 ch = edg_ch[i]; if (ch == NONE) continue;
          u32 k = edg_key[i];
          if (klive[k]) { if (!liveN[ch]) st.push_back(ch); }
          else pending.push_back((u64)k << 32 | ch);
        }
        continue;
      }
      if (liveN[t]) continue;
      liveN[t] = 1;
      if (edg_ptr[t + 1] > edg_ptr[t]) st.push_back(t | FLAG);
      for (u32 i = ru_ptr[t]; i < ru_ptr[t + 1]; i++) {
        u32 x = ru[i];
        if (x & FLAG) { x &= ~FLAG; if (!klive[x]) { klive[x] = 1; newkeys++; } }
        else if (x < N) fine_const(x);
      }
    }
    if (pending.size() > maxpend) maxpend = pending.size();
    if (!newkeys) break;
    newkeys = 0; rounds++;
    size_t w = 0;
    for (size_t i = 0; i < pending.size(); i++) {
      u64 e = pending[i]; u32 k = (u32)(e >> 32), ch = (u32)e;
      if (klive[k]) { if (!liveN[ch]) st.push_back(ch); }
      else pending[w++] = e;
    }
    pending.resize(w);
  }
  u64 nf = 0, nl = 0, nk = 0;
  for (u32 i = 0; i < N; i++) nf += fine[i];
  for (u32 i = 0; i < NN; i++) nl += liveN[i];
  for (u32 i = 0; i < K; i++) nk += klive[i];
  fprintf(stderr, "closure: %llu of %u constants, %llu of %u nodes, %llu of %u keys used; %llu rounds; waiting edges %zu (peak %llu)\n",
          (unsigned long long)nf, N, (unsigned long long)nl, NN, (unsigned long long)nk, K,
          (unsigned long long)rounds, pending.size(), (unsigned long long)maxpend);
  std::string pre = argv[2];
  { FILE *f = fopen((pre + ".fine.bin").c_str(), "wb"); fwrite(fine.data(), 1, N, f); fclose(f); }

  std::sort(pending.begin(), pending.end());
  std::vector<uint8_t> seenN(NN, 0), seenC(N, 0); std::vector<u32> vN, vC, stack;
  struct Row { u64 w; u32 nc, sup, mass, owner; char kd; std::string nm; bool cut; size_t dep0, dep1, sup0, sup1; };
  std::vector<Row> rows; std::vector<u32> deps, sups;
  u64 ldead = 0, nparam = 0, nfield = 0;
  const size_t LIMIT = 3000000;
  for (size_t a = 0; a < pending.size();) {
    size_t b = a; u32 kid = (u32)(pending[a] >> 32);
    while (b < pending.size() && (u32)(pending[b] >> 32) == kid) b++;
    u64 key = keys.rev[kid]; int ty = (int)(key & 3); Row row; row.cut = false;
    if (ty == 2) { ldead += b - a; a = b; continue; }
    if (ty == 1) {
      u32 cid = (u32)((key >> 2) >> 16), j = (u32)((key >> 2) & 0xFFFF);
      if (cid >= N || !fine[cid]) { a = b; continue; }
      row.owner = cid; row.kd = 'p';
      row.nm = j < pnames[cid].size() ? pnames[cid][j] : std::to_string(j);
      nparam++;
    } else {
      u32 fk = (u32)(key >> 2), sid = fk >> 12, j = fk & 4095;
      auto it = structs.find(sid);
      if (it == structs.end() || it->second.ind >= N || !fine[it->second.ind]) { a = b; continue; }
      row.owner = it->second.ind; row.kd = 'f';
      row.nm = j < it->second.names.size() ? it->second.names[j] : std::to_string(j);
      nfield++;
    }
    for (size_t i = a; i < b; i++) stack.push_back((u32)pending[i]);
    row.sup0 = sups.size();
    for (size_t i = a; i < b; i++) {
      u32 g = (u32)pending[i];
      u32 c = (u32)(std::upper_bound(cnode.begin(), cnode.end(), g) - cnode.begin()) - 1;
      bool dup = false;
      for (size_t q = row.sup0; q < sups.size(); q++) if (sups[q] == c) { dup = true; break; }
      if (!dup && sups.size() - row.sup0 < 60) sups.push_back(c);
    }
    row.sup1 = sups.size();
    while (!stack.empty()) {
      u32 g = stack.back(); stack.pop_back();
      if (g == NONE || liveN[g] || seenN[g]) continue;
      if (vN.size() >= LIMIT) { row.cut = true; stack.clear(); break; }
      seenN[g] = 1; vN.push_back(g);
      for (u32 i = ru_ptr[g]; i < ru_ptr[g + 1]; i++) {
        u32 x = ru[i];
        if ((x & FLAG) || x >= N || fine[x] || seenC[x]) continue;
        seenC[x] = 1; vC.push_back(x);
        for (u32 q = cnode[x]; q < cnode[x + 1]; q++) stack.push_back(q);
      }
      for (u32 i = edg_ptr[g]; i < edg_ptr[g + 1]; i++) stack.push_back(edg_ch[i]);
    }
    row.w = 0;
    for (u32 c : vC) if (r0[c] > 0) row.w += r1[c] - r0[c] + 1;
    row.nc = (u32)vC.size(); row.sup = (u32)(b - a); row.mass = (u32)vN.size();
    row.dep0 = deps.size();
    if (row.w) { std::sort(vC.begin(), vC.end()); for (size_t i = 0; i < vC.size() && i < 400; i++) deps.push_back(vC[i]); }
    row.dep1 = deps.size();
    rows.push_back(row);
    for (u32 g : vN) seenN[g] = 0;
    for (u32 c : vC) seenC[c] = 0;
    vN.clear(); vC.clear();
    a = b;
  }
  std::sort(rows.begin(), rows.end(), [](const Row &x, const Row &y) {
    if (x.w != y.w) return x.w > y.w;
    if (x.mass != y.mass) return x.mass > y.mass;
    return x.owner < y.owner; });
  FILE *f = fopen((pre + ".keys.tsv").c_str(), "w"), *d = fopen((pre + ".keydeps.tsv").c_str(), "w");
  for (const Row &r : rows) {
    auto m = mods.find(cmod[r.owner]);
    fprintf(f, "%llu\t%u\t%s\t%s\t%s\t%u\t%u%s\t%s\t%u\t%c\n", (unsigned long long)r.w, r.nc, r.kd == 'p' ? "param" : "field",
            name[r.owner].c_str(), r.nm.c_str(), r.sup, r.mass, r.cut ? "+" : "", m == mods.end() ? "?" : m->second.c_str(),
            r0[r.owner], kind[r.owner]);
    {
      fprintf(d, "%s :: %s\t%llu\tS", name[r.owner].c_str(), r.nm.c_str(), (unsigned long long)r.w);
      for (size_t i = r.sup0; i < r.sup1; i++) {
        auto sm = mods.find(cmod[sups[i]]);
        fprintf(d, "\t%s@%s:%u", name[sups[i]].c_str(), sm == mods.end() ? "?" : sm->second.c_str(), r0[sups[i]]);
      }
      fprintf(d, "\tD");
      for (size_t i = r.dep0; i < r.dep1; i++) fprintf(d, "\t%s", name[deps[i]].c_str());
      fputc('\n', d);
    }
  }
  fclose(f); fclose(d);
  fprintf(stderr, "supplied but unused: %llu parameters, %llu fields; unused local values %llu\n",
          (unsigned long long)nparam, (unsigned long long)nfield, (unsigned long long)ldead);
  return 0;
}

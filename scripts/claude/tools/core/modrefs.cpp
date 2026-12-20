// modrefs < dump.txt > pairs.tsv
// For every project module: the modules whose constants its constants refer to (kernel references in the dump).
// Output: "M idx name" lines, then "R module referenced-module" lines (indices), each pair once.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <unordered_map>
#include <vector>
int main() {
  char *line = nullptr; size_t cap = 0; ssize_t n;
  std::vector<uint32_t> cmod;                                   // constant id -> module index
  std::unordered_map<uint32_t, std::vector<uint32_t>> refs;     // module -> referenced constant ids
  std::unordered_map<uint32_t, size_t> mark;                    // size after the last dedupe
  uint32_t cur = 0; bool have = false;
  while ((n = getline(&line, &cap, stdin)) > 0) {
    char t = line[0];
    if (t == 'r') {
      if (!have) continue;
      auto &v = refs[cur];
      const char *p = line + 1;
      while (*p && *p != '|') {
        while (*p == ' ') p++;
        if (*p < '0' || *p > '9') break;
        uint32_t x = 0;
        while (*p >= '0' && *p <= '9') x = x * 10 + (*p++ - '0');
        v.push_back(x);
      }
      size_t &m = mark[cur];
      if (v.size() > 2 * m + 4096) {
        std::sort(v.begin(), v.end()); v.erase(std::unique(v.begin(), v.end()), v.end()); m = v.size();
      }
    } else if (t == 'C') {
      char *e; unsigned long id = strtoul(line + 2, &e, 10);
      while (*e == ' ') e++;
      while (*e && *e != ' ') e++;                               // kind
      unsigned long md = strtoul(e, &e, 10);
      if (cmod.size() <= id) cmod.resize(id + 1, 0xffffffffu);
      cmod[id] = (uint32_t)md; cur = (uint32_t)md; have = true;
    } else if (t == 'M') {
      fputs(line, stdout);
    }
  }
  for (auto &kv : refs) {
    std::vector<uint32_t> ms;
    for (uint32_t c : kv.second) if (c < cmod.size() && cmod[c] != 0xffffffffu && cmod[c] != kv.first) ms.push_back(cmod[c]);
    std::sort(ms.begin(), ms.end()); ms.erase(std::unique(ms.begin(), ms.end()), ms.end());
    for (uint32_t m : ms) printf("R %u %u\n", kv.first, m);
  }
  return 0;
}

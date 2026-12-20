#include <cstdint>
#include <cstdio>
#include <cstring>
int main() {
  char *line = nullptr; size_t cap = 0; ssize_t n;
  uint64_t c[256] = {0}, refs = 0, uses = 0, emptyr = 0, usesonly = 0, maxn = 0, curn = 0, big = 0, ep = 0, ef = 0, el = 0;
  while ((n = getline(&line, &cap, stdin)) > 0) {
    unsigned char t = line[0]; c[t]++;
    if (t == 'r') {
      const char *bar = strchr(line, '|');
      uint64_t a = 0, b = 0;
      for (const char *p = line + 1; p < bar; p++) if (*p == ' ' && p[1] != '|' && p[1] != ' ') a++;
      for (const char *p = bar; *p; p++) if (*p == ' ' && p[1] > ' ') b++;
      refs += a; uses += b;
      if (!a && !b) emptyr++; if (!a && b) usesonly++;
    } else if (t == 'N') { curn++; }
    else if (t == 'C') { if (curn > maxn) maxn = curn; if (curn > 100000) big++; curn = 0; }
    else if (t == 'E') { if (line[2] == 'p') ep++; else if (line[2] == 'f') ef++; else el++; }
  }
  for (int i = 0; i < 256; i++) if (c[i]) printf("%c %llu\n", i, (unsigned long long)c[i]);
  printf("refs %llu uses %llu r-empty %llu r-uses-only %llu maxnodes %llu consts>100k-nodes %llu E:p %llu f %llu l %llu\n",
         (unsigned long long)refs, (unsigned long long)uses, (unsigned long long)emptyr, (unsigned long long)usesonly,
         (unsigned long long)maxn, (unsigned long long)big, (unsigned long long)ep, (unsigned long long)ef, (unsigned long long)el);
}

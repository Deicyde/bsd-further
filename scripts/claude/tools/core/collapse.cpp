// collapse < dump-v2 > dump-plain : one node per constant holding every project constant it mentions.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <vector>
int main() {
  char *line = nullptr; size_t cap = 0; ssize_t n;
  std::vector<uint32_t> refs; bool have = false;
  static char obuf[1 << 22]; setvbuf(stdout, obuf, _IOFBF, sizeof obuf);
  auto flush = [&]() {
    if (!have) return;
    std::sort(refs.begin(), refs.end());
    refs.erase(std::unique(refs.begin(), refs.end()), refs.end());
    fputs("N 0\n", stdout);
    if (!refs.empty()) {
      fputc('r', stdout);
      for (uint32_t r : refs) fprintf(stdout, " %u", r);
      fputs(" |\n", stdout);
    }
    refs.clear();
  };
  while ((n = getline(&line, &cap, stdin)) > 0) {
    char t = line[0];
    if (t == 'r') {
      const char *p = line + 1;
      for (;;) {
        while (*p == ' ') p++;
        if (*p < '0' || *p > '9') break;
        uint32_t v = 0;
        while (*p >= '0' && *p <= '9') { v = v * 10 + (*p - '0'); p++; }
        refs.push_back(v);
      }
    } else if (t == 'N' || t == 'E') {
    } else if (t == 'C') {
      flush(); have = true; fwrite(line, 1, n, stdout);
    } else {
      fwrite(line, 1, n, stdout);
    }
  }
  flush();
  return 0;
}

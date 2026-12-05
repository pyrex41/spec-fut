/* Qualification fixture: deterministic candidate crash or divergent response. */
#include <stdio.h>
#include <stdlib.h>

int main(void) {
    char frame[256];
    if (!fgets(frame, sizeof(frame), stdin)) return 1;
    if (getenv("SHADOW_MISMATCH")) puts("0 0 0 0 0 0 0 0 -9");
    return 0;
}

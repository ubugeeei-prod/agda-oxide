// The proof-state timeline: every distinct state the infoview showed, oldest
// first, bounded, so the reader can scrub back through a proof's history.

export type Entry<T> = { state: T; key: string; time: number; pinned: boolean };

export class Timeline<T> {
  readonly limit: number;
  #entries: Entry<T>[] = [];

  constructor(limit: number) {
    if (!(limit >= 2)) throw new RangeError("a timeline keeps at least two states");
    this.limit = limit;
  }

  get length() {
    return this.#entries.length;
  }

  at(index: number): Entry<T> | undefined {
    return this.#entries[index];
  }

  get latest(): Entry<T> | undefined {
    return this.#entries[this.#entries.length - 1];
  }

  /** Record a state unless its key equals the latest one's. Past the limit,
      the oldest unpinned state is dropped; the latest is always kept.
      Returns whether a state was added. */
  push(state: T, key: string, time: number): boolean {
    if (this.latest?.key === key) return false;
    this.#entries.push({ state, key, time, pinned: false });
    if (this.#entries.length > this.limit) {
      const oldest = this.#entries.findIndex((entry) => !entry.pinned);
      this.#entries.splice(oldest >= 0 && oldest < this.#entries.length - 1 ? oldest : 0, 1);
    }
    return true;
  }

  /** Pin or unpin a state, keeping it past the limit. Pinned states may
      fill all but the latest place. */
  toggle(index: number): boolean {
    const entry = this.#entries[index];
    if (!entry) return false;
    if (!entry.pinned && this.#entries.filter((e) => e.pinned).length >= this.limit - 1)
      return false;
    entry.pinned = !entry.pinned;
    return true;
  }

  /** The indices of pinned states, oldest first. */
  pinned(): number[] {
    return this.#entries.flatMap((entry, index) => (entry.pinned ? [index] : []));
  }
}

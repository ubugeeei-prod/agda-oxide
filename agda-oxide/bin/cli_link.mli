val wrapper_source : Lower.result_kind -> arena:int -> string
(** The C source of the program that calls a checked entry of this kind and
    prints its result. A closed entry prints one value. An entry over natural
    numbers reads 1 to 4096 comma-separated inputs from its argument, rejects
    the batch before printing when any result fails, and prints one result per
    line. An entry that takes an arena of [arena] bytes receives a static arena
    that it resets for each input. *)

(* The tokens of annotations. They stand apart from the grammar because the lexer needs
   them, and a grammar with a parameter keeps its own to itself. *)

(* punctuation *)
%token COLON
%token DOT
%token SCOLON
%token COMMA
%token LBRACE
%token RBRACE
%token LCBRACE
%token RCBRACE
%token LBRACK
%token RBRACK
%token LDBRACK
%token RDBRACK
%token SETOP
%token SETCL
%token BIGOR
%token EOF

%token ANNOT_OPEN
%token ANNOT_CLOSE

%token <string> STRING
%token <Z.t> INTEGER
%token <string> IDENTIFIER
%token <string> LVAR
%token <string> LOC

(* Type things *)
%token INT16T
%token INTT
%token CHART
%token FLOATT
%token LONGT
%token SINGLET
%token PTRT
%token FUNPTRT
%token STRUCT

(* Gil Type things *)
%token GINTT
%token GSETT
%token GLISTT

(* Key words *)
%token VERIFY
%token IMPORT
%token NOUNFOLD
%token FACTS
%token IF
%token ELSE
%token PREDICATE
%token ABSTRACT
%token PURE
%token LEMMA
%token HYPOTHESIS
%token CONCLUSIONS
%token PROOF
%token SPECIFICATION
%token AXIOMATIC
%token REQUIRES
%token ENSURES
%token FOLD
%token UNFOLD
%token REC_UNFOLD
%token UNFOLD_ALL
%token SYMB_EXEC
%token APPLY
%token ASSERT
%token INVARIANT
%token FOR_LOOP
%token BRANCH
%token BIND
%token NULL
%token NIL
%token EMP
%token TRUE
%token FALSE
%token CTRUE
%token CFALSE
%token FORALL
%token MALLOCED
%token ARRAY
%token PART
%token MALLOCED_ARRAY
%token UNDEFS
%token PERM
%token ZEROS

(* BinOps *)
%token MALLOCPOINTSTO
%token GLOBALPOINTSTO
%token POINTSTO
%token IMPLIES
%token STAR
%token LOR
%token LAND
%token LEQ
%token LLT
%token LLEQ
%token AND
%token OR
%token LT
%token PLUS
%token MINUS
%token DIV
%token PTRPLUS
%token LSTCONS
%token LSTCAT
%token ENOT
%token LNOT
%token EQ
%token LSETMEM
%token SETSUB
%token SETMEM
%token SETDIFF

(* UnOps & lists *)
%token LEN
%token LSUB
%token INTSIN

(* NOps *)
%token SETUNION

%%

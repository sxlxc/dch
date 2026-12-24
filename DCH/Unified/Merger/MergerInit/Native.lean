module

public import DCH.Unified.Merger.MergerInit.Header
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

namespace Native

abbrev R := Fin 32
abbrev Code := Routine 32 10
abbrev Op := Step 32 10
structure S where
  reg : R → Word
  g : Rows 10

def S.mem (s : S) (f : Rows 10) : Store 32 10 := ⟨s.reg,s.g ∪ f⟩
def S.put (s : S) (i : R) (x : Word) : S := ⟨Function.update s.reg i x,s.g⟩
def port (i : Fin 10) : R := ⟨16+i.val,by omega⟩
def hdr (s : S) : Row := fun i => s.reg (port i)
def Valid (g : Rows 10) (w : Word) := ∀ i, w = .ptr i → i ∈ g.keys

structure Good (f : Rows 10) (s : S) : Prop where
  sep : s.g.Disjoint f
  layout : Blocks (hdr s) Init.fields s.g
  safe : ∀ i r, s.g.lookup i = some r → ∀ j, Valid s.g (r j)
  nil : s.reg 8 = .nil

variable {s t u : S} {f : Rows 10} {p q : Code} {k l n m : ℕ}
structure Run (f : Rows 10) (p : Code) (s t : S) (k n : ℕ) : Prop where
  go : p.Runs (s.mem f) (t.mem f) k ((s.mem f).size+n)
  ok : Good f t
  inc : HeapSub s.g t.g

theorem Run.mono (a : Run f p s t k n) (x : k ≤ l) (y : n ≤ m) : Run f p s t l m :=
  ⟨a.go.mono x (Nat.add_le_add_left y _),a.ok,a.inc⟩

def seq (p q : Code) : Code := .seq 8 p q
theorem Run.then (a : Run f p s t k n) (b : Run f q t u l m) :
    Run f (seq p q) s u (k+1+l) (n+m) :=
  ⟨(Routine.seq_runs 8 a.go b.go).mono le_rfl (by have := a.go.output_size; omega),
    b.ok,fun _ _ h => b.inc _ _ (a.inc _ _ h)⟩

theorem Run.more {i : R} (a : Run f p s t k n)
    (b : Run f (repeatWhileNeq i 8 8 p) t u l m) (ne : s.reg i ≠ s.reg 8) :
    Run f (repeatWhileNeq i 8 8 p) s u (k+2+l) (n+m) :=
  ⟨(whileNeq_step ne a.go b.go).mono le_rfl (by have := a.go.output_size;omega),
    b.ok,fun _ _ h => b.inc _ _ (a.inc _ _ h)⟩

theorem Good.stop (a : Good f s) {i : R} (e : s.reg i = .nil) :
    Run f (repeatWhileNeq i 8 8 p) s s 1 0 :=
  ⟨whileNeq_done (e.trans a.nil.symm),a,fun _ _ => id⟩

private theorem extendBlocks {h : Row} {ls : List Slot} {g : Rows 10} {a b : Fin 10}
    {i : ℕ} {v : Row} (x : Blocks h ls g) (m : (a,b) ∈ ls)
    (nd : (ls.map Prod.fst).Nodup) (new : i ∉ g) (link : v b = h a) :
    Blocks (Function.update h a (.ptr i)) ls (g.insert i v) := by
  induction x with
  | nil => contradiction
  | @cons j k xs u w ids d keys uniq sp tail ih =>
    rw [Finmap.mem_union,not_or] at new
    rw [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp m with e|m
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      obtain ⟨ys,key,no,path⟩ := (Selection.ListHeap.push (f:=b)
        (w:=h a) (h:=u) ⟨ids,keys,uniq,sp⟩ new.1 link).path
      rw [rows_insert_union new.2]
      refine .cons (rows_disjoint_insert_left d new.2) key no (by simpa using path)
        (tail.congr fun z hz => ?_)
      exact (Function.update_of_ne (fun e => nd.1 (List.mem_map.mpr ⟨z,hz,e⟩)) _ _).symm
    have ne : j ≠ a := fun e => nd.1 (List.mem_map.mpr ⟨_,m,e.symm⟩)
    have dis := rows_disjoint_insert_left (row:=v) (rows_disjoint_comm d) new.1
    rw [rows_union_comm d,rows_insert_union new.1,rows_union_comm dis]
    exact .cons (rows_disjoint_comm dis) keys uniq (by simpa [ne] using sp) (ih m nd.2 new.2)

theorem Good.push {i : ℕ} {v : Row} {a b : Fin 10} (x : Good f s)
    (slot : (a,b) ∈ Init.fields) (new : i ∉ (s.mem f).heap)
    (link : v b = hdr s a) (safe : ∀ j, Valid s.g (v j))
    (heap : t.g = s.g.insert i v) (heads : hdr t = Function.update (hdr s) a (.ptr i))
    (nil : t.reg 8 = s.reg 8) : Good f t := by
  change i ∉ s.g ∪ f at new
  rw [Finmap.mem_union,not_or] at new
  refine ⟨by rw [heap];exact rows_disjoint_insert_left x.sep new.2,?_,?_,nil.trans x.nil⟩
  · rw [heads,heap];exact extendBlocks x.layout slot (by decide) new.1 link
  intro j r lk l k eq
  rw [heap,keys_insert_eq];apply Finset.mem_insert_of_mem
  rw [heap] at lk
  by_cases e : j = i
  · subst j;rw [Finmap.lookup_insert] at lk
    obtain rfl := Option.some.inj lk;exact safe l _ eq
  rw [Finmap.lookup_insert_of_ne _ e] at lk
  exact x.safe _ _ lk l _ eq

theorem Good.head (x : Good f s) {a b : Fin 10} (m : (a,b) ∈ Init.fields) :
    Valid s.g (hdr s a) := fun _ e => x.layout.front m e

theorem Good.read (x : Good f s) : HeapSub f (s.mem f).heap := fun _ _ => under x.sep

end Native
end DCH.Unified.Merger.MergerInit

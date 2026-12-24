module

public import DCH.Unified.Merger.MergerInit.Ownership
import all DCH.Unified.Merger.SymbolicCreate
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

namespace Selection

open Gaps

inductive Bounds (h : Rows 10) : Word → List SymGap → Prop
  | nil : Bounds h .nil []
  | cons {i r g gs} (lk : h.lookup i = some r)
      (lo : column h (r 0) g.lo) (hi : column h (r 1) g.hi)
      (tail : Bounds h (r 2) gs) : Bounds h (.ptr i) (g::gs)

inductive Candidates (h : Rows 10) : Word → List Marker → Prop
  | nil : Candidates h .nil []
  | cons {i r m ms} (lk : h.lookup i = some r)
      (origin : column h (r 3) m.origin) (left : column h (r 0) m.left)
      (right : column h (r 1) m.right) (tail : Candidates h (r 2) ms) :
      Candidates h (.ptr i) (m::ms)

def Previous (h : Rows 10) (w : Word) : Option SymX → Prop
  | none => w = .nil
  | some x => column h w x

variable {f h : Rows 10} {w : Word} {gs : List SymGap} {ms : List Marker}

theorem col_mono {x : SymX} (c : column f w x) (inc : HeapSub f h) : column h w x := by
  obtain ⟨i,e,a⟩ := c
  refine ⟨i,e,?_⟩
  have pt {j p} (q : TaggedPointRow f j p) : TaggedPointRow h j p := by
    obtain ⟨v,l,r⟩ := q;exact ⟨v,inc _ _ l,r⟩
  cases x with
  | point =>
    obtain ⟨r,j,l,b,d,p⟩ := a
    exact ⟨r,j,inc _ _ l,b,d,pt p⟩
  | meet =>
    obtain ⟨v,j,k,l,m,z,a,c,d,e,f,u,w,y,t⟩ := a
    exact ⟨v,j,k,l,m,inc _ _ z,a,c,d,e,f,pt u,pt w,pt y,pt t⟩

theorem Bounds.ofTape {s : Mem} {base : Rows 10} (out : Out s f base gs)
    (inc : HeapSub s.heap h) : Bounds h (s.reg 1) gs := by
  obtain ⟨g,ads,eq,_,_,_,_,path,cells⟩ := out.rows
  have sub : HeapSub g h := by
    intro i r lk
    apply inc;rw [eq];exact (Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some lk)).trans lk
  have pts : HeapSub base h := fun _ _ lk => inc _ _ (out.read _ _ (out.inc _ _ lk))
  clear * - path cells sub pts
  generalize s.reg 1 = w at path ⊢
  induction gs generalizing ads w with
  | nil =>
    cases ads with
    | nil => change w = .nil at path;rw [path];exact .nil
    | cons => contradiction
  | cons x xs ih =>
    cases ads with
    | nil => contradiction
    | cons i ids =>
      obtain ⟨⟨r,j,k,l,a,b,_,p,q⟩,tail⟩ := cells
      obtain ⟨rfl,v,lk,sp⟩ := path
      obtain rfl := Option.some.inj (l.symm.trans lk)
      exact .cons (sub _ _ l) (col_mono ⟨j,a,p⟩ pts) (col_mono ⟨k,b,q⟩ pts) (ih ids tail _ sp)

theorem Owned.inc {a b} (o : Owned f h a b) : HeapSub f h := by
  obtain ⟨_,_,rfl,_,d,_⟩ := o.parts
  exact fun _ _ => under d

structure Built (f : Rows 10) (s : Mem) (bs : List Band) (xs : List Exit) : Prop where
  mem : Owned f s.heap (s.reg 10) (s.reg 12)
  rows : Records s.heap (s.reg 10) bs
  entries : Entries s.heap .nil xs (s.reg 11)
  nil : s.reg 8 = .nil
  lt : s.reg 14 = Machine.value .lt

structure Ready (f : Rows 10) (s : Mem) (gs : List SymGap) (ms : List Marker)
    (prev : Option SymX) (bs : List Band) (xs : List Exit) : Prop extends Built f s bs xs where
  bounds : Bounds f (s.reg 1) gs
  stream : Candidates f (s.reg 0) ms
  last : Previous f (s.reg 2) prev

theorem Built.keep {s t : Mem} {bs xs} (a : Built f s bs xs) (eq : t.heap = s.heap)
    (save : ∀ i ∈ ([8,10,11,12,14] : List (Fin 16)), t.reg i = s.reg i) : Built f t bs xs := by
  constructor
  · rw [eq,save 10 (by decide),save 12 (by decide)];exact a.mem
  · rw [eq,save 10 (by decide)];exact a.rows
  · rw [eq,save 11 (by decide)];exact a.entries
  · exact (save 8 (by decide)).trans a.nil
  exact (save 14 (by decide)).trans a.lt

theorem grow {i : ℕ} {r : Row} (new : i ∉ h) : HeapSub h (h.insert i r) :=
  fun j v lk => (Finmap.lookup_insert_of_ne _ (fun (e : j = i) =>
    new (e ▸ Finmap.mem_iff.mpr ⟨v,lk⟩))).trans lk

end Selection
end DCH.Unified.Merger.MergerInit

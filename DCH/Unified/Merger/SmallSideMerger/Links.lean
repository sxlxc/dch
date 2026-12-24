module

public import DCH.Unified.Merger.SmallSideMerger.Geometry
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SmallSideMerger
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine
open FingerTree24Mut (Step)
open scoped Classical


open ScanSafety Release

def Back (h : Rows 10) (f : Fin 10) : Word → List Cell → Prop
  | _, [] => True
  | w, c::cs => (∃ r, h.lookup c.addr = some r ∧ r f = w) ∧ Back h f (.ptr c.addr) cs

def lastPtr (xs : List Cell) := head xs.reverse

def Safe (d : Directory) (I : Inputs) (h : Rows 10) :=
  ∀ i r, h.lookup i = some r → ∀ f : Fin 10, ∀ j, r f = .ptr j →
    j ∈ h.keys ∨ ∃ p ∈ I.points, j = d.base p

structure Edit (f : Fin 10) (h g : Rows 10) : Prop where
  keys : g.keys = h.keys
  read : ∀ i r, h.lookup i = some r → ∃ v, g.lookup i = some v ∧
    (∀ j, j ≠ f → v j = r j) ∧ (v f = r f ∨ Ref h.keys (v f))

variable {h g a frame : Rows 10} {f j : Fin 10} {xs : List Cell} {w : Word}
    {k : Cell → ℕ} {d : Directory} {I : Inputs}

theorem Edit.trans (e : Edit f h g) (b : Edit f g a) : Edit f h a := by
  refine ⟨b.keys.trans e.keys,?_⟩
  intro i r l
  obtain ⟨v,lk,p,q⟩ := e.read _ _ l
  obtain ⟨u,rd,x,y⟩ := b.read _ _ lk
  refine ⟨u,rd,fun j ne => (x j ne).trans (p j ne),?_⟩
  rcases y with y|y
  · rwa [y]
  exact .inr (e.keys ▸ y)

theorem Edit.set {i : ℕ} {v : Row} (lk : h.lookup i = some v) (bound : Ref h.keys w) :
    Edit f h (h.insert i (Function.update v f w)) := by
  refine ⟨by rw [keys_insert_eq,Finset.insert_eq_of_mem (Finmap.mem_of_lookup_eq_some lk)],?_⟩
  intro j r l
  by_cases e : j = i
  · subst j
    obtain rfl := Option.some.inj (l.symm.trans lk)
    exact ⟨_,Finmap.lookup_insert _,fun _ ne => Function.update_of_ne ne ..,
      .inr (by simpa using bound)⟩
  exact ⟨r,(Finmap.lookup_insert_of_ne _ e).trans l,fun _ _ => rfl,.inl rfl⟩

theorem Edit.sep (e : Edit f h g) (dis : h.Disjoint frame) : g.Disjoint frame :=
  fun _ m => dis _ (Finmap.mem_keys.mp (e.keys ▸ Finmap.mem_keys.mpr m))

theorem Edit.safe (e : Edit f h g) (ok : Safe d I h) : Safe d I g := by
  intro i v lk j z ptr
  have m : i ∈ h.keys := e.keys ▸ Finmap.mem_of_lookup_eq_some lk
  obtain ⟨r,l⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp m)
  obtain ⟨u,rd,eq,b⟩ := e.read _ _ l
  obtain rfl := Option.some.inj (rd.symm.trans lk)
  rw [e.keys]
  by_cases ne : j = f
  · subst j
    rcases b with b|b
    · exact ok _ _ l _ _ (b.symm.trans ptr)
    exact .inl (b _ ptr)
  exact ok _ _ l _ _ ((eq _ ne).symm.trans ptr)

theorem Edit.source (e : Edit f h g) (z : 0 ≠ f) (n : j ≠ f)
    (src : Copy.Source h (.report j) xs) : Copy.Source g (.report j) xs := by
  induction xs with
  | nil => trivial
  | cons c cs ih =>
    obtain ⟨⟨r,l,x,y⟩,_,tail⟩ := src
    obtain ⟨v,m,b,_⟩ := e.read _ _ l
    exact ⟨⟨v,m,(b 0 z).trans x,(b j n).trans y⟩,trivial,ih tail⟩

theorem Edit.back (e : Edit f h g) (n : j ≠ f) (src : Back h j w xs) : Back g j w xs := by
  induction xs generalizing w with
  | nil => trivial
  | cons c cs ih =>
    obtain ⟨⟨r,l,x⟩,tail⟩ := src
    obtain ⟨v,m,b,_⟩ := e.read _ _ l
    exact ⟨⟨v,m,(b j n).trans x⟩,ih tail⟩

theorem Edit.thread (e : Edit f h g) (one : 1 ≠ f) (two : 2 ≠ f)
    (src : Thread h k xs) : Thread g k xs := by
  induction xs with
  | nil => trivial
  | cons c cs ih =>
    obtain ⟨⟨r,l,x,y⟩,m,tail⟩ := src
    obtain ⟨v,lk,b,_⟩ := e.read _ _ l
    exact ⟨⟨v,lk,(b 1 one).trans x,(b 2 two).trans y⟩,
      Finmap.mem_keys.mp (e.keys.symm ▸ Finmap.mem_keys.mpr m),ih tail⟩

theorem source_live (src : Copy.Source h (.report j) xs) {c : Cell} (m : c ∈ xs) :
    c.addr ∈ h.keys := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨⟨_,lk,_⟩,_,tl⟩ := src
    rcases List.mem_cons.mp m with rfl|m
    · exact Finmap.mem_of_lookup_eq_some lk
    exact ih tl m

theorem head_ref (src : Copy.Source h (.report j) xs) : Ref h.keys (head xs) := by
  intro i ptr
  obtain ⟨c,m,rfl⟩ := List.mem_map.mp (head_mem ptr)
  exact source_live src m

end DCH.Unified.Merger.SmallSideMerger

module

public import DCH.Unified.Merger.DirectLinks.Layout
public import DCH.Unified.Merger.PhysMergerImpl.Cut
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerWindow
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands
open FingerTree24Mut (Step)
open scoped Classical

namespace Hull
open DirectLinks (fieldAt at_read DLL Inside)
open Arena (front back Thread setLink)

def links (h : Rows 10) : RecordFields.Extra 2 := fun i => ![fieldAt h i 8,fieldAt h i 9]

/-- Only the two overlay fields are writable. No base, partner, shortcut,
source link, search node or splitter finger changes. -/
structure Edit (h g : Rows 10) (xs : List ℕ) : Prop where
  keys : g.keys = h.keys
  outside : ∀ i ∉ xs, g.lookup i = h.lookup i
  low : ∀ i, ∀ j : Fin 10, j.val < 8 → fieldAt g i j = fieldAt h i j

variable {h g u : Rows 10} {xs ys : List ℕ} {l r : Word}

theorem Edit.refl (h : Rows 10) (xs : List ℕ) : Edit h h xs :=
  ⟨rfl,fun _ _ => rfl,fun _ _ _ => rfl⟩

theorem Edit.thenDo (a : Edit h g xs) (b : Edit g u ys) {zs : List ℕ}
    (x : xs ⊆ zs) (y : ys ⊆ zs) : Edit h u zs :=
  ⟨b.keys.trans a.keys,fun i m => (b.outside i (fun k => m (y k))).trans
    (a.outside i (fun k => m (x k))),fun i j lt => (b.low i j lt).trans (a.low i j lt)⟩

theorem Edit.sep (a : Edit h g xs) {f : Rows 10} (dis : h.Disjoint f) : g.Disjoint f :=
  fun i m => dis i (Finmap.mem_keys.mp (a.keys ▸ Finmap.mem_keys.mpr m))

theorem dll_iff : DLL h 8 9 l xs ↔ Thread (links h) l xs .nil := by
  induction xs generalizing l with
  | nil => exact Iff.rfl
  | cons i is ih =>
    rw [DLL,Thread,ih]
    rfl

def touch (h : Rows 10) (port : Word) (d : Fin 2) (w : Word) :=
  match port with
  | .ptr i => Link.putField h i (if d = 0 then 8 else 9) w
  | _ => h

theorem touch_spec {d : Fin 2} (live : Inside h l) (hit : ∀ i, Word.ptr i = l → i ∈ xs) :
    Edit h (touch h l d r) xs ∧ links (touch h l d r) = setLink (links h) l d r := by
  rcases live with rfl|⟨i,m,rfl⟩
  · exact ⟨Edit.refl ..,rfl⟩
  obtain ⟨row,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp m)
  let f : Fin 10 := if d = 0 then 8 else 9
  let v := Function.update row f r
  have eq : touch h (.ptr i) d r = h.insert i v := by simp [touch,Link.putField,lk,v,f]
  rw [eq]
  have away (k : ℕ) (ne : k ≠ i) (j) :
      fieldAt (h.insert i v) k j = fieldAt h k j := by
    simp only [fieldAt,Finmap.lookup_insert_of_ne _ ne]
  refine ⟨⟨by rw [keys_insert_eq,Finset.insert_eq_of_mem m],
    fun k n => Finmap.lookup_insert_of_ne _ (fun e => n (e.symm ▸ hit i rfl)),?_⟩,?_⟩
  · intro k j lt
    by_cases e : k = i
    · subst k
      rw [at_read (Finmap.lookup_insert _),at_read lk]
      exact Function.update_of_ne (show j ≠ f by unfold f;split <;> omega) ..
    exact away k e j
  funext k j
  by_cases e : k = i
  · subst k
    fin_cases d <;> fin_cases j <;> simp +decide [links,setLink,fieldAt,lk,v,f]
  rw [Arena.setLink_away _ _ _ _ (fun z => e (Word.ptr.inj z))]
  simp [links,away k e]

theorem glued {a b : Word} (left : Thread (links h) .nil xs a)
    (right : Thread (links h) b ys r) (nd : (xs ++ ys).Nodup)
    (fst : Inside h (back xs .nil)) (snd : Inside h (front ys .nil))
    (endp : front ys r = front ys .nil) :
    let v := touch h (back xs .nil) 1 (front ys .nil)
    let g := touch v (front ys .nil) 0 (back xs .nil)
    Edit h g (xs ++ ys) ∧ Thread (links g) .nil (xs ++ ys) r := by
  intro v g
  obtain ⟨one,eq⟩ := touch_spec (d:=1) (r:=front ys .nil) (xs:=xs) fst
    (fun _ e => Arena.back_mem e)
  have alive : Inside v (front ys .nil) := by unfold Inside;rw [one.keys];exact snd
  obtain ⟨two,eq'⟩ := touch_spec (d:=0) (r:=back xs .nil) (xs:=ys) alive
    (fun _ e => Arena.front_mem e)
  obtain ⟨nx,ny,sep⟩ := List.nodup_append.mp nd
  refine ⟨one.thenDo two (List.subset_append_left ..) (List.subset_append_right ..),?_⟩
  unfold g
  rw [eq',Arena.thread_append,endp]
  have tl : Thread (links v) b ys r := right.mono fun i m => by
    rw [show links v = _ from eq]
    exact Arena.setLink_away _ _ _ _ (fun e => sep i (Arena.back_mem e) i m rfl)
  refine ⟨?_,tl.frontChange ny _⟩
  rw [show links v = _ from eq]
  exact (left.backChange nx _).mono fun i m =>
    Arena.setLink_away _ _ _ _ (fun e => sep i m i (Arena.front_mem e) rfl)

end Hull

end DCH.Unified.Merger.PhysMergerWindow

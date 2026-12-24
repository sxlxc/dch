module
public import DCH.Unified.Merger.DisjointCoreCreate.Carve
public import DCH.Unified.Merger.DisjointCoreCreate.Lanes
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open SymbolicCreate (HeapSub)
open DCH.JoinDelete.Physical (Directory)
variable {h k : Heap} {xs out : List Loc}

def Walk (k : Heap) : List Loc → Prop
  | [] => True
  | v::vs => (∃ r, k.lookup v.addr = some r ∧ r 1 = first vs ∧ r 2 = .ptr v.cache) ∧
    k.lookup v.cache = some (cacheRow v) ∧ Walk k vs

theorem walk {d : Directory} {b : Bool} {p : Word} (a : RowsAt d b true h p xs)
    (ready : ∀ v ∈ out, Ready h v) (nd : (ids out).Nodup) : Walk (doubly h out) xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons v vs ih =>
    obtain ⟨_,_,_,_,lk,rd,tail⟩ := a
    have fr := scalar_away lk (z:=(v.point.tag.code : ℝ)) rfl ready
    obtain ⟨_,_,_,read⟩ := link_row (x:=scanned [] [] out) nd rd
    exact ⟨⟨_,read,rfl,rfl⟩,(doubly_away fr).trans lk,ih tail⟩

private theorem put_back {i : ℕ} {r : Row} (lk : h.lookup i = some r) :
    (h.erase i).insert i r = h := by
  apply Finmap.ext_lookup
  intro j
  by_cases e : j = i
  · subst j;rw [Finmap.lookup_insert,lk]
  rw [Finmap.lookup_insert_of_ne _ e,Finmap.lookup_erase_ne e]

theorem walk_owns (path : Walk k xs) (sub : HeapSub h k)
    (keys : h.keys = (inv xs).toFinset) (nd : (inv xs).Nodup) :
    locators.owns (first xs) h := by
  induction xs generalizing h with
  | nil =>
    have e : h = ∅ := by
      apply Finmap.ext_lookup
      intro i
      simp [Finmap.lookup_eq_none,← Finmap.mem_keys,keys,inv,ids]
    rw [e];exact Chain.nil
  | cons v vs ih =>
    obtain ⟨⟨r,lr,one,two⟩,lc,tail⟩ := path
    have perm : (v.addr :: v.cache :: inv vs).Perm (inv (v::vs)) :=
      List.Perm.cons _ List.perm_middle.symm
    obtain ⟨fr,uniq⟩ := List.nodup_cons.mp (perm.nodup_iff.mpr nd)
    obtain ⟨ne,fresh⟩ := not_or.mp (mt List.mem_cons.mpr fr)
    obtain ⟨free,d⟩ := List.nodup_cons.mp uniq
    have eqKeys : (inv (v::vs)).toFinset = (v.addr :: v.cache :: inv vs).toFinset := by
      ext i;simpa only [List.mem_toFinset] using (perm.mem_iff (a:=i)).symm
    rw [eqKeys,List.toFinset_cons,List.toFinset_cons] at keys
    have fetch (i : ℕ) (m : i ∈ h.keys) {u} (lk : k.lookup i = some u) : h.lookup i = some u := by
      obtain ⟨q,rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp m)
      exact rd.trans ((sub _ _ rd).symm.trans lk)
    have l := fetch _ (by rw [keys];simp) lr
    have c := fetch _ (by rw [keys];simp) lc
    let g := (h.erase v.cache).erase v.addr
    have kg : g.keys = (inv vs).toFinset := by
      change ((h.erase v.cache).erase v.addr).keys = _
      rw [Finmap.keys_erase,Finmap.keys_erase,keys,Finset.erase_insert_of_ne ne,
        Finset.erase_insert (by simp [ne,fresh]),Finset.erase_insert (by simpa using free)]
    have inc : HeapSub g k := by
      intro i r lk
      obtain ⟨e,m⟩ := Finmap.mem_erase.mp (Finmap.mem_of_lookup_eq_some lk)
      have n := (Finmap.mem_erase.mp m).1
      unfold g at lk
      rw [Finmap.lookup_erase_ne e,Finmap.lookup_erase_ne n] at lk
      exact sub _ _ lk
    have row := (Finmap.lookup_erase_ne ne).trans l
    have eq : (g.insert v.addr r).insert v.cache (cacheRow v) = h := by
      unfold g;rw [put_back row,put_back c]
    rw [← eq]
    exact ownPair (ih tail inc kg d) (by simp [g]) (by simp [g]) ne one two rfl

end DCH.Unified.Merger.DisjointCoreCreate

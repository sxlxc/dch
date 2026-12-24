module
public import DCH.Unified.Merger.TwoPhaseEngine.Unlink
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

variable {D : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {f : Heap} {s : Opening.Mem} {τ : Params}
  {scan : ReachableScan D r I J K G u b flip p xs f s}

open ArchivePath DCH.Unified.JoinDelete

/-- Thread one header field, leaving all other fields untouched. -/
def wire (h : Heap) (j : Fin 10) : List ℕ → Heap
  | [] => h
  | i::is => updField (wire h j is) (some i) j (front is)

variable {h : Heap} {j k : Fin 10} {is js : List ℕ}

theorem wire_keys (h : Heap) (j : Fin 10) (is : List ℕ) :
    (wire h j is).keys = h.keys := by
  induction is with
  | nil => rfl
  | cons i is ih => rw [wire,updField_keys,ih]

theorem wire_away (h : Heap) (j : Fin 10) {i : ℕ} (m : i ∉ is) :
    (wire h j is).lookup i = h.lookup i := by
  induction is with
  | nil => rfl
  | cons a is ih =>
    simp only [List.mem_cons,not_or] at m
    rw [wire,updField_lookup_ne _ _ (mt Option.some.inj (Ne.symm m.1)),ih m.2]

theorem wire_walk (h : Heap) (j : Fin 10) (nd : is.Nodup) (live : ∀ i ∈ is, i ∈ h) :
    Walk (wire h j is) j is := by
  induction is with
  | nil => trivial
  | cons i is ih =>
    obtain ⟨off,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨row,lk⟩ := Finmap.mem_iff.mp (live i List.mem_cons_self)
    refine ⟨⟨_,updField_lookup_self _ _ ((wire_away h j off).trans lk),Function.update_self ..⟩,
      (ih nd fun _ m => live _ (.tail _ m)).update _ (.inr ?_)⟩
    exact fun y m eq => off (Option.some.inj eq ▸ m)

theorem wire_keep (path : Walk h j js) (ne : j ≠ k) (is : List ℕ) :
    Walk (wire h k is) j js := by
  induction is with
  | nil => exact path
  | cons _ _ ih => exact ih.update _ (.inl ne)

def wireSpine (h : Heap) (is : List ℕ) := wire (wire h 8 is) 7 is.reverse

theorem wireSpine_spec {a : Lists} (c : Chains h a) (nd : is.Nodup) (sub : is ⊆ both a) :
    let k := wireSpine h is
    k.keys = h.keys ∧ Chains k a ∧ SpineCore.Extract.line k is ∧
      ∀ i ∉ both a, k.lookup i = h.lookup i := by
  intro k
  have live (i) (m : i ∈ is) := c.mem (sub m)
  refine ⟨by simp [k,wireSpine,wire_keys],⟨fun d => ⟨?_,?_⟩,c.unique⟩,
    ⟨wire_keep (wire_walk h 8 nd live) (by decide) _,wire_walk _ _ (List.nodup_reverse.mpr nd) ?_⟩,?_⟩
  · exact wire_keep (wire_keep (c.path d).1 (by decide) _) (by decide) _
  · exact wire_keep (wire_keep (c.path d).2 (by decide) _) (by decide) _
  · intro i m
    rw [←Finmap.mem_keys,wire_keys,Finmap.mem_keys]
    exact live _ (List.mem_reverse.mp m)
  intro i off
  have no : i ∉ is := fun n => off (sub n)
  rw [show k = wire (wire h 8 is) 7 is.reverse from rfl,
    wire_away _ _ (mt List.mem_reverse.mp no),wire_away _ _ no]

def Slab.exteriorSpine (a : Slab τ (ofScan scan)) :=
  (SpineCore.Extract.addresses scan.x).filter fun i => decide (i ∈ both a.remaining)

theorem Slab.spine_sub (a : Slab τ (ofScan scan)) : a.exteriorSpine ⊆ both a.remaining :=
  fun _ m => of_decide_eq_true (List.mem_filter.mp m).2

theorem Slab.spine_nd (a : Slab τ (ofScan scan)) : a.exteriorSpine.Nodup := by
  have sub (n : ℕ) (l r : List SiteData) :
      ∃ rest, (SpineCore.interleave n l r ++ rest).Perm (l ++ r) := by
    induction n generalizing l r with
    | zero => exact ⟨_,List.Perm.refl _⟩
    | succ n ih =>
      cases l with
      | nil => exact ⟨_,List.Perm.refl _⟩
      | cons z zs =>
        rw [SpineCore.interleave]
        split
        · obtain ⟨_,p⟩ := ih r zs
          exact ⟨_,(p.trans List.perm_append_comm).cons z⟩
        obtain ⟨_,p⟩ := ih zs r
        exact ⟨_,p.cons z⟩
  obtain ⟨_,g,_⟩ := a.closed
  have nd := ArchivePath.unique g
  rw [both_eq] at nd
  obtain ⟨_,perm⟩ := sub scan.x.both.length (History.plain scan.x false) (History.plain scan.x true)
  have inc : (History.plain scan.x false ++ History.plain scan.x true).Sublist
      (scan.x.serial false ++ scan.x.serial true) :=
    List.filter_sublist.append List.filter_sublist
  have same := (((scan.x.serial_perm false).append (scan.x.serial_perm true)).map
    SiteData.addr).nodup_iff.mpr nd
  have all := (perm.map SiteData.addr).nodup_iff.mpr ((inc.map _).nodup same)
  rw [List.map_append] at all
  exact (List.nodup_append.mp all).1.filter _

end DCH.Unified.Merger.TwoPhaseEngine

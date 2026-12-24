module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.SpineCore.Shape
public import DCH.Unified.Merger.SpineCore.Contacts
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open DisjointCoreCreate.Bridge (Consecutive)
open scoped Classical

variable {x : Data} {v u : Loc} {d : Bool} {h : Heap} {r : ℕ}

def Supported (x : Data) (I : Inputs) (H : Finset Point) (h : Heap) :=
  ∀ᶠ t in levels, Assigned x t (Init.Axis.columns t (painted t I H) x) h

theorem Assigned.move {g : Heap} {t : Params} {c : Columns} (a : Assigned x t c h)
    (keep : ∀ v ∈ x.all, g.lookup v.cache = h.lookup v.cache) : Assigned x t c g :=
  fun v m _ lk => a _ m _ ((keep v m).symm.trans lk)

theorem enabled_of_pin {t : Params} {A : Inputs} (g : Graph x r h)
    (dir : BareDirection t A x d) (mv : v ∈ x.lane d) (need : PinnedVertex t A x d v) :
    Enabled x v := by
  have side := DisjointCoreFront.lane_side g mv
  rcases need with clear|⟨c,_,u,p,n,e⟩
  · left
    cases eq : v.shortcut with
    | none => rfl
    | some j =>
      have mem := g.shortcut _ (inAll mv) j eq
      rw [side] at mem
      obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mem
      obtain ⟨k,ev,lt⟩ := (dir.owners v mv a ma).mp eq
      have mk : k ∈ x.family t d := List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨a,ma,ev⟩)
      exact (lt.not_ge ((mem_clippedRegion.mp clear.1).2 k mk)).elim
  exact .inr ⟨u,by rw [side];exact p,fun q => n (q.trans e)⟩

theorem unique_before {a b : List Loc} (nd : (x.lane d).Nodup)
    (p : x.lane d = a ++ v::b) (q : Consecutive (x.lane d) u v) :
    a.getLast? = some u := by
  obtain ⟨l,z,e⟩ := q
  have f : x.lane d = (l++[u]) ++ v::z := by simpa using e
  have size {left right : List Loc} (eq : x.lane d = left ++ v::right) :
      (x.lane d).idxOf v = left.length := by
    rw [eq] at nd ⊢
    have ne : v ∉ left := fun m => (List.nodup_append.mp nd).2.2 _ m _ List.mem_cons_self rfl
    rw [List.idxOf_append_of_notMem ne,List.idxOf_cons_self,Nat.add_zero]
  have same := List.append_inj_left (p.symm.trans f) ((size p).symm.trans (size f))
  simp [same]

theorem enabled_iff (g : Graph x r h) {a b : List Loc}
    (p : x.lane d = a ++ v::b) :
    Enabled x v ↔ v.shortcut = none ∨ ∃ u, a.getLast? = some u ∧ u.shortcut ≠ v.shortcut := by
  unfold Enabled
  rw [DisjointCoreFront.lane_side g (show v ∈ x.lane d by simp [p])]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨u,h,n⟩
    have nd := g.unique
    simp only [Data.ids,List.nodup_cons,List.nodup_append] at nd
    have all := nd.2.1.1.1.1
    rw [Data.all,List.map_append,List.nodup_append] at all
    have lane : ((x.lane d).map Loc.addr).Nodup := by
      cases d
      · exact all.1
      exact all.2.1
    exact ⟨_,unique_before (lane.of_map _) p h,n⟩
  rintro ⟨u,h,n⟩
  obtain ⟨l,eq⟩ := List.getLast?_eq_some_iff.mp h
  exact ⟨_,⟨l,b,by simpa [eq] using p⟩,n⟩

end DCH.Unified.Merger.SpineCore

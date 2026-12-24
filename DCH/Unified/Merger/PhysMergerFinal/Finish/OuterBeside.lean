module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OuterSplit
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OuterCarried
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace OwnerPatch
open SpineCore.Init SpineCore.Init.Cross Set
open TieBookWrapper (Row)
variable {x : Data} {root : ℕ} {base g h : Heap} {tab : IncidentTable}
  {I A : Inputs} {K : Finset Point} {name : Name} {τ : Params} {c : Columns}
  {o : OwnerRec} {d high : Bool} {z y : SiteData} {us vs zs : List SiteData}

theorem same_cut {l r l' r' : List SiteData} (nd : (l ++ r).Nodup)
    (seq : l ++ r = l' ++ r') (m : near d l r = some z)
    (n : near d l' r' = some z) : l = l' ∧ r = r' := by
  have cut {l r t : List SiteData} (nd : (l ++ (t ++ r)).Nodup)
      (m : near d l (t ++ r) = some z) (n : near d (l ++ t) r = some z) : t = [] := by
    by_contra ne
    cases d
    · have old : z ∈ r := List.mem_of_mem_head? n
      have new : z ∈ t := by
        cases t with
        | nil => contradiction
        | cons y ys =>
          change some y = some z at m
          exact (Option.some.inj m) ▸ List.mem_cons_self
      exact (List.nodup_append.mp (List.nodup_append.mp nd).2.1).2.2 _ new _ old rfl
    have old : z ∈ l := List.mem_of_getLast? m
    have new : z ∈ t := by
      have some_ := List.getLast?_eq_getLast_of_ne_nil ne
      change (l ++ t).getLast? = some z at n
      rw [List.getLast?_append,some_,Option.some_or] at n
      exact List.mem_of_getLast? (some_.trans n)
    exact (List.nodup_append.mp nd).2.2 _ old _ (List.mem_append_left _ new) rfl
  rcases List.append_eq_append_iff.mp seq with ⟨t,h,e⟩|⟨t,h,e⟩
  · subst l' r
    rw [cut nd m n]
    simp
  subst l r'
  rw [List.append_assoc] at nd
  rw [cut nd n m]
  simp

structure Beside (f : SiteData → SiteData) (us ms vs l r : List SiteData)
    (a b : List SiteData) : Prop where
  cut : a ++ b = us ++ (ms ++ vs)
  kept : ∀ d, near d l r = (near d a b).map f
  sub : ∀ d z, near d a b = some z → z ∈ us ++ vs

theorem beside {f : SiteData → SiteData} {l r ms news : List SiteData}
    (seq : l ++ r = us.map f ++ (news ++ vs.map f))
    (ne : l ++ r ≠ []) (off : ∀ d z, near d l r = some z → z ∉ band (us.map f) news (vs.map f)) :
    ∃ a b, Beside f us ms vs l r a b := by
  rcases outside_split seq ne off with ⟨t,e,n,tail⟩|⟨t,e,n,tail⟩
  · obtain ⟨a,b,rfl,rfl,rfl⟩ := List.map_eq_append_iff.mp e
    subst r
    refine ⟨a,b ++ (ms ++ vs),?_,?_,?_⟩
    · simp
    · intro d
      cases b with
      | nil => contradiction
      | cons y ys => cases d <;> simp [near]
    intro d z m
    apply List.mem_append_left
    cases d
    · cases b with
      | nil => contradiction
      | cons y ys =>
        change some y = some z at m
        rw [←Option.some.inj m]
        exact List.mem_append_right _ List.mem_cons_self
    exact List.mem_append_left _ (List.mem_of_getLast? m)
  obtain ⟨a,b,rfl,rfl,rfl⟩ := List.map_eq_append_iff.mp e
  subst l
  have na : a ≠ [] := by simpa using n
  refine ⟨us ++ (ms ++ a),b,?_,?_,?_⟩
  · simp
  · intro d
    cases d
    · simp [near]
    simp [near,List.getLast?_eq_getLast_of_ne_nil na]
  intro d z m
  apply List.mem_append_right
  cases d
  · exact List.mem_append_right _ (List.mem_of_mem_head? m)
  change (us ++ (ms ++ a)).getLast? = some z at m
  have last := List.getLast?_eq_getLast_of_ne_nil na
  simp only [List.getLast?_append,last,Option.some_or] at m
  exact List.mem_append_left _ (List.mem_of_getLast? (last.trans m))

end OwnerPatch

end DCH.Unified.Merger.PhysMergerFinal.Finish

module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutLane
import Mathlib.Tactic

/-! A lane interval can be scanned forward on the prepared frame.
Only its last successor has to be saved and temporarily replaced by nil. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore SpineFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open ArchivePath TaggedLane Crossing CutList Extract
namespace Retiring
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : ArchivePath.State}
  {x data : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  {vs : List Loc}
variable {base g k dst before rawHeap : Heap} {tab : IncidentTable} {ws : Port → Word}
  {mid : Machine} {d : Bool} {v z : Loc} {i : ℕ} {row : Row} {c : Cut}
  {gone : Finset Cut} {cs : List Cut}

open Start DisjointCoreBack DisjointCoreCreate RenewPrep MergerBands SymbolicCreate
variable {src out : Memory} {job : Work root I J K G u b flip p xs h f src out}
  {pre tail : List Loc} {left right : List Cut} {w : Renew.Window}

def successor (vs tail : List Loc) : Word :=
  if vs.isEmpty then .nil else InitLane.first tail

def Visible (job : Work root I J K G u b flip p xs h f src out) (d : Bool) (g : Heap) :=
  ∀ v ∈ job.data.lane d, g.lookup v.addr = job.ext.lookup v.addr ∧
    g.lookup v.cache = job.ext.lookup v.cache

theorem visible (a : Shadow root d (surviving job d) job.ext)
    (inc : cs ⊆ surviving job d) (sub : HeapSub job.ext g) :
    Visible job d (retained g cs) := by
  intro v m
  obtain ⟨l,r⟩ := locator_off a m inc
  obtain ⟨_,lk,_⟩ := job.post.nodes _ _ m
  obtain ⟨_,rd,_⟩ := cache_fields job m
  exact ⟨(Arena.clearedRows_lookup ..).trans ((ite_eq_right l).trans ((sub _ _ lk).trans lk.symm)),
    (Arena.clearedRows_lookup ..).trans ((ite_eq_right r).trans ((sub _ _ rd).trans rd.symm))⟩

theorem loc_fields (job : Work root I J K G u b flip p xs h f src out)
    (span : job.data.lane d = pre ++ v :: tail) :
    ∃ row, job.ext.lookup v.addr = some row ∧ row 1 = InitLane.first tail ∧
      row 2 = .ptr v.cache ∧ LaneMark (job.data.lane d) v (row 7) := by
  have lt : pre.length < (job.data.lane d).length := by simp [span]
  have at_ : (job.data.lane d)[pre.length] = v := by simp [span]
  obtain ⟨_,_,⟨_,lk,_,n,p,_,_,_,o⟩,_⟩ := (job.post.lanes d).cells _ lt
  rw [at_] at lk p o
  refine ⟨_,lk,?_,p,o⟩
  rw [n,span,List.map_append,DisjointCore.next,InitLane.first,front,
    List.getElem?_append_right (by simp)]
  simp [List.head?_eq_getElem?]

theorem next_saved (vis : Visible job d g) (span : job.data.lane d = pre ++ vs ++ tail) :
    SavedNext g (laneTail vs) (successor vs tail) := by
  cases vs using List.reverseRecOn with
  | nil => rfl
  | append_singleton vs v =>
    have eq : job.data.lane d = (pre ++ vs) ++ v :: tail := by simpa using span
    obtain ⟨_,lk,n,_⟩ := loc_fields job eq
    have rd := (vis v (by simp [eq])).1.trans lk
    simp only [SavedNext,laneTail,List.map_append,List.map_singleton,List.getLast?_concat]
    exact ⟨_,rd,by cases vs <;> exact n⟩

theorem addr_cut (span : job.data.lane d = pre ++ vs ++ tail) :
    (vs.map Loc.addr).Nodup := by
  have nd := (job.post.lanes d).unique
  rw [span,List.map_append,List.map_append] at nd
  exact (List.nodup_append.mp (List.nodup_append.mp nd).1).2.1

theorem cache_cut (span : job.data.lane d = pre ++ vs ++ tail) :
    (vs.map Loc.cache).Nodup := by
  have nd := cache_nd job d
  rw [span,List.map_append,List.map_append] at nd
  exact (List.nodup_append.mp (List.nodup_append.mp nd).1).2.1

theorem path (vis : Visible job d g) (span : job.data.lane d = pre ++ vs ++ tail) :
    RenewPrep.Lane (trimmed g vs) .nil vs := by
  have cache (v) (m : v ∈ vs) : TaggedPointRow (trimmed g vs) v.cache v.point := by
    have old : v ∈ job.data.lane d := by simp [span,m]
    obtain ⟨_,lk,key,_⟩ := cache_fields job old
    have off : laneTail vs ≠ some v.cache := by
      intro e
      obtain ⟨z,mz,addr⟩ := List.mem_map.mp (List.mem_of_getLast? e)
      exact cache_ne job old (show z ∈ job.data.lane d by simp [span,mz]) addr.symm
    exact ⟨_,(updField_lookup_ne 1 .nil off).trans ((vis _ old).2.trans lk),
      key 0 (by decide),key 1 (by decide),key 2 (by decide)⟩
  have with_link (v) (l r : List Loc) (eq : vs = l ++ v::r) :
      ∃ row, (trimmed g vs).lookup v.addr = some row ∧ row 2 = .ptr v.cache ∧
        row 1 = InitLane.first r := by
    have cut : job.data.lane d = (pre ++ l) ++ v :: (r++tail) := by simp [span,eq]
    obtain ⟨_,lk,n,key,_⟩ := loc_fields job cut
    have rd := (vis v (by simp [cut])).1.trans lk
    cases r with
    | nil =>
      have last : laneTail vs = some v.addr := by simp [laneTail,eq]
      rw [trimmed,last]
      exact ⟨_,updField_lookup_self _ _ rd,by simp +decide [key],Function.update_self ..⟩
    | cons z zs =>
      have nd := addr_cut span
      rw [eq,List.map_append,List.map_cons] at nd
      have sep := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
      have off : laneTail vs ≠ some v.addr := by
        intro e
        have last : ((z::zs).map Loc.addr).getLast? = some v.addr := by
          simpa [laneTail,eq,List.getLast?_eq_some_getLast] using e
        exact sep (List.mem_of_getLast? last)
      exact ⟨_,(updField_lookup_ne 1 .nil off).trans rd,key,n⟩
  let H := trimmed g vs
  change RenewPrep.Lane H .nil vs
  change ∀ v ∈ vs, TaggedPointRow H v.cache v.point at cache
  change ∀ v l r, vs = l ++ v::r → ∃ row, H.lookup v.addr = some row ∧
    row 2 = .ptr v.cache ∧ row 1 = InitLane.first r at with_link
  clear_value H
  clear span
  induction vs with
  | nil => trivial
  | cons v vs ih =>
    obtain ⟨_,rd,link,next_⟩ := with_link v [] vs rfl
    exact ⟨⟨_,rd,link,by cases vs <;> exact next_⟩,cache _ List.mem_cons_self,
      by simp,ih (fun z m => cache z (.tail _ m)) (fun z l r eq =>
        with_link z (v::l) r (by rw [eq]; rfl))⟩

end Retiring
end DCH.Unified.Merger.PhysMergerFinal.Finish

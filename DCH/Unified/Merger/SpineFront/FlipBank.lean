module
public import DCH.Unified.Merger.SpineFront.FlipMark
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open ArchivePath SymbolicApply
open CutList Extract
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : Machine}
  {x : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  (post : PostSlab root I J K G u b flip p xs h f (low s) owned ext x a lo hi rows l r)

variable {l₀ c q : Row}

def flipLane := Routine.seq (main 19) (loadPatch.toRoutine (main 0))
  (RegisterMap.program demoteOne scratch)

include post
theorem PostSlab.flip_lane {v : Full} (eq : core v = s) {pkt : Word}
    (cand : Candidates (bank s) x lo a.pivot hi pkt) (rd : FlipCells a ext l₀ c q) :
    ∃ t, let g := flipHeap ext a l₀ c q (flipWord x a lo hi)
      flipLane.Runs v t (181 + 3 * predClock polyOrient) s.size ∧
      Split t.heap owned (g ∪ f) ∧ g.Disjoint f ∧ t.size = s.size ∧ (core t).reg = s.reg ∧
      (aux t).reg (markBank centerAliveReg) =
        .scalar (if flag x a lo hi (singlePatch a) then 1 else 0) := by
  subst s
  obtain ⟨y,load,eq,ports⟩ := loadPatch_runs v
  obtain ⟨z,run,res,bit⟩ := post.demoteOne_runs cand ports rd
  have call := RegisterMap.runs _ scratch y.reg run
  unfold aux at call
  rw [RegisterMap.store_gather] at call
  obtain ⟨part,dis⟩ := post.split.swap post.disjoint
  obtain ⟨out,sep⟩ := res.swap dis
  refine ⟨_,(Routine.seq_runs (main 19) load call).mono (by omega) (max_le le_rfl le_rfl),
    out,sep,?_,?_,?_⟩
  · change z.heap.keys.card = (low (core v)).heap.keys.card
    rw [res.size,rd.keys,part.size]
  · rw [←eq]
    funext i
    exact RegisterMap.outside scratch y.reg z.reg (fun j => (ne_main i j).symm)
  exact (RegisterMap.inside scratch y.reg z.reg _).trans bit

def single (x : Data) (a : Anchors) (lo hi : Loc) :=
  assigned x lo a.pivot hi (lowerLoc a.pivot)

omit post in
theorem flip_access (rd : FlipCells a ext l₀ c q) :
    ∃ z, (flipHeap ext a l₀ c q (flipWord x a lo hi)).lookup a.pivot.addr = some z ∧
      z 2 = .ptr a.pivot.cache ∧ z 7 = optPtr (single x a lo hi).shortcut := by
  exact ⟨_,Finmap.lookup_insert _,rd.link,by rw [Function.update_self,single,assigned_word];rfl⟩

open TaggedLane
theorem PostSlab.flip_preserves (_rd : FlipCells a ext l₀ c q) {i} (m : i ∈ cutKeys x) :
    (flipHeap ext a l₀ c q (flipWord x a lo hi)).lookup i = ext.lookup i := by
  obtain ⟨_,_,_,live,_⟩ := post.input
  have mp := inAll (anchor_lane post.near (show a.pivot ∈ [lo,a.pivot,hi] by simp))
  have nd := live.graph.unique
  simp only [Data.ids,List.nodup_cons,List.nodup_append] at nd
  have off {j} (n : j ∈ laneIds x) : i ≠ j := fun e => nd.2.1.2.2 _ n _ m e.symm
  rw [flipHeap,Finmap.lookup_insert_of_ne _ (off (loc_key mp)),
    Finmap.lookup_insert_of_ne _ (off (node_key mp)),Finmap.lookup_insert_of_ne _ (off (cache_key mp))]

theorem PostSlab.flip_neighbor (rd : FlipCells a ext l₀ c q) {z : Loc} (mz : z ∈ [lo,hi]) :
    ∃ row, (flipHeap ext a l₀ c q (flipWord x a lo hi)).lookup z.addr = some row ∧
      row 2 = .ptr z.cache := by
  have all := inAll (anchor_lane post.near (show z ∈ [lo,a.pivot,hi] by simp at mz ⊢;tauto))
  obtain ⟨_,lk,ptr⟩ := (post.cache all).1
  obtain ⟨_,_,_,live,_⟩ := post.input
  have mp := inAll (anchor_lane post.near (show a.pivot ∈ [lo,a.pivot,hi] by simp))
  by_cases eq : z.addr = a.pivot.addr
  · rw [eq] at lk
    cases Option.some.inj (lk.symm.trans rd.locator)
    obtain ⟨_,r,p,_⟩ := flip_access (x:=x) (lo:=lo) (hi:=hi) rd
    rw [eq];exact ⟨_,r,p.trans (rd.link.symm.trans ptr)⟩
  rw [flipHeap,Finmap.lookup_insert_of_ne _ eq,
    Finmap.lookup_insert_of_ne _ (node_apart live.graph all mp).1,
    Finmap.lookup_insert_of_ne _ (live.graph.separate all mp).1]
  exact ⟨_,lk,ptr⟩

end DCH.Unified.Merger.SpineFront

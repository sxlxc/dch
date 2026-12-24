module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ArchiveWalk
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
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

open ArchivePath (Walk)
open SpineCore.Init (ptr Feed)
variable {first : First a target elapsed τ} {g base : Heap} {ys zs : List SiteData}

theorem spine_walk {pre : List SiteData} (path : Links g (pre ++ zs)) :
    Walk g 8 (zs.map SiteData.addr) := by
  induction zs generalizing pre with
  | nil => trivial
  | cons z zs ih =>
    obtain ⟨row,rd,_,next⟩ := path pre z zs rfl
    refine ⟨⟨row,rd,?_⟩,ih (pre:=pre ++ [z]) (by simpa using path)⟩
    rwa [front,List.head?_map]

def heads (v : Refine.Scratch) : Fin 3 → Word :=
  ![v 0,v 1,if v 2 = .nil then v 0 else v 1]

def names (zs : List SiteData) := zs.map SiteData.addr

def feeds (p : Passage first s y events div initial final work) :
    Fin 3 → List ℕ :=
  ![names p.result.sta,names p.result.edit,names (p.result.fresh.map Prod.snd)]

theorem hptr (p : Passage first s y events div initial final work) :
    heads final = front ∘ feeds p := by
  have a := p.result.normal.left.head
  have c := p.result.normal.right.head
  have nil := p.result.normal.right.empty
  have eq : ptr (p.result.fresh.map Prod.snd) =
      ptr (TwoPhaseEngine.pick (Publish.order p.result.t) p.result.sta p.result.edit) := by
    have m := p.result.weave.1
    rw [←m.2.1,←m.2.2]
    have f := p.result.follows
    generalize Publish.order p.result.t = d at f ⊢
    generalize p.result.fresh = rows at f ⊢
    cases f with
    | done d => cases d <;> rfl
    | @step d z rest _ _ => cases d <;> rfl
  have raw := congrArg heads p.hands
  refine raw.trans ?_
  have large : 2 < R_win+R_tp := by unfold R_win;omega
  have l : Heads.recorded p.result.t p.extra 0 = ptr p.result.sta := by
    rw [Heads.recorded,Function.update_of_ne (show (0 : Fin (R_win+R_tp)) ≠ 2 from by
        intro e
        have bad := congrArg Fin.val e
        change 0 % (R_win+R_tp) = 2 % (R_win+R_tp) at bad
        rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at bad
        contradiction),
      Function.update_of_ne (show (0 : Fin (R_win+R_tp)) ≠ 1 from by
        intro e
        have bad := congrArg Fin.val e
        change 0 % (R_win+R_tp) = 1 % (R_win+R_tp) at bad
        rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at bad
        contradiction),Function.update_self]
    exact a
  have r : Heads.recorded p.result.t p.extra 1 = ptr p.result.edit := by
    rw [Heads.recorded,Function.update_of_ne (show (1 : Fin (R_win+R_tp)) ≠ 2 from by
        intro e
        have bad := congrArg Fin.val e
        change 1 % (R_win+R_tp) = 2 % (R_win+R_tp) at bad
        rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at bad
        contradiction),
      Function.update_self]
    exact c
  funext i;fin_cases i
  · exact l
  · exact r
  change (if Heads.recorded p.result.t p.extra 2 = .nil then
    Heads.recorded p.result.t p.extra 0 else Heads.recorded p.result.t p.extra 1) =
    ptr (p.result.fresh.map Prod.snd)
  rw [l,r,eq,TwoPhaseEngine.pick,Publish.order,nil]
  rw [Heads.recorded,Function.update_self]
  split <;> rename_i h <;> simp [h]

def feedField (i : Fin 3) : Fin 10 := if i = 2 then 8 else 1

theorem feed_paths (edit : PerturbedEdit I K b p xs J G flip)
    (search : Bridge.Searches job events div)
    (geo : ∀ᶠ σ in levels, Emit.Occurrences events σ (painted σ I K) (painted σ J G))
    (pass : Passage first s y events div initial final work) :
    ∀ i, Walk y.heap (feedField i) (feeds pass i) := by
  obtain ⟨g,sp,_,_,l,r⟩ := archives edit search geo pass
  have pub := pass.result.published
  have inc : Contains g y.heap := fun _ _ rd => pub.split.read ((swapSplit sp).read rd)
  intro i
  fin_cases i
  · exact l.move (fun _ _ _ rd => ⟨_,inc _ _ rd,rfl⟩)
  · exact r.move (fun _ _ _ rd => ⟨_,inc _ _ rd,rfl⟩)
  exact spine_walk (pre:=[]) (pub.links.mono (fun _ _ rd => pub.split.read rd))

end DCH.Unified.Merger.PhysMergerFinal.Finish

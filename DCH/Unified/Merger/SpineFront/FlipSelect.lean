module
public import DCH.Unified.Merger.SpineFront.FlipPins
public import DCH.Unified.Merger.SpineFront.CutFields
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open FingerTree24Mut (Step)
open Extract CutList

def chooseFlip : Step 140 10 := .seqList [
  .read 125 7 4,
  .ifEq 4 133 (.read 126 2 2) (.read 125 2 2),
  .ifEq 4 131 (.read 127 2 3) (.read 125 2 3)]

def flipSelect := Routine.seq 19 (chooseFlip.toRoutine 0) (repoint.toRoutine 0)
open CutList Extract
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : Machine}
  {x : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  (post : PostSlab root I J K G u b flip p xs h f (low s) owned ext x a lo hi rows l r)

variable {l₀ c n : Row} (rd : FlipCells a ext l₀ c n) {v : Machine} {pkt : Word}

include post rd
theorem PostSlab.flip_select
    (cand : Candidates (bank v) x lo a.pivot hi pkt)
    {g : Heap}
    (drop : DroppedCut root x b (obsolete x b a lo hi flip xs) (lowered ext x a lo hi l₀ c n) g)
    (sp : Split v.heap g (owned ∪ f)) :
    ∃ t, flipSelect.Runs v t 34 v.size ∧
      Split t.heap (repaired g lo a.pivot hi [single x a lo hi])
        (owned ∪ f) ∧ t.size = v.size ∧ ∀ i : Fin 140, i = 1 ∨ 4 < i.val → t.reg i = v.reg i := by
  let fresh := single x a lo hi
  let west := (westGuard lo hi [fresh]).cache
  let east := (eastGuard lo hi [fresh]).cache
  let y := ((v.put 4 (optPtr fresh.shortcut)).put 2 (.ptr west)).put 3 (.ptr east)
  have lp : v.reg 126 = .ptr lo.addr := cand.before
  have rp : v.reg 127 = .ptr hi.addr := cand.after
  have pp : v.reg 125 = .ptr a.pivot.addr := cand.pivotPtr
  obtain ⟨_,left,lc⟩ := post.flip_neighbor rd (z:=lo) (by simp)
  obtain ⟨_,right,rc⟩ := post.flip_neighbor rd (z:=hi) (by simp)
  obtain ⟨_,loc,key,tag⟩ := flip_access (x:=x) (lo:=lo) (hi:=hi) rd
  obtain ⟨_,_,_,live,_⟩ := post.input
  have preserve {v : Loc} (m : v ∈ [lo,a.pivot,hi]) :
      g.lookup v.addr = (lowered ext x a lo hi l₀ c n).lookup v.addr := by
    have key := TaggedLane.loc_key (inAll (anchor_lane post.near m))
    have nd := List.nodup_cons.mp live.graph.unique
    exact drop.same (fun e => nd.1 (e ▸ List.mem_append_left _ (List.mem_append_left _ key)))
      (fun hit => (List.nodup_append.mp (List.nodup_append.mp nd.2).1).2.2 _ key _ hit rfl)
  have left := (preserve (v:=lo) (by simp)).trans left
  have right := (preserve (v:=hi) (by simp)).trans right
  have loc := (preserve (v:=a.pivot) (by simp)).trans loc
  change _ = optPtr fresh.shortcut at tag
  have lw : v.reg 131 = optPtr lo.shortcut := cand.west
  have rw_ : v.reg 133 = optPtr hi.shortcut := cand.east
  have ev : chooseFlip.exec v = some y := by
    have eq : fresh.cache = a.pivot.cache := rfl
    have same (p q : Option ℕ) : optPtr p = optPtr q ↔ p = q := by
      cases p <;> cases q <;> simp [optPtr]
    by_cases L : fresh.shortcut = lo.shortcut <;>
      by_cases R : fresh.shortcut = hi.shortcut <;>
      simp +decide [chooseFlip,Step.seqList,Step.exec,lp,rp,pp,sp.read loc,
        sp.read left,sp.read right,tag,key,lc,rc,Store.put,y,west,east,
        westGuard,eastGuard,guardRowsExcept,lw,rw_,same,L,R,eq]
    all_goals split_ifs <;> simp +decide [rp,sp.read right,rc,lw,eq]
  have one : (chooseFlip.toRoutine 0).Runs v y 13 v.size := (Step.sound _ 0 ev).1.mono (by decide) le_rfl
  have keep (i : Fin 140) (m : i = 1 ∨ 4 < i.val) : y.reg i = v.reg i := by
    simp [y,Store.put,show i ≠ 4 by omega,show i ≠ 2 by omega,show i ≠ 3 by omega]
  have same : bank y = bank v := funext fun j => keep (Fin.natAdd 124 j) (.inr (by simp;omega))
  have go : ∃ t, repoint.exec y = some t ∧
      Split t.heap (repaired g lo a.pivot hi [fresh]) (owned ∪ f) ∧
      ∀ i, i ≠ 0 → t.reg i = y.reg i := by
    have access {z : Loc} (mz : z ∈ [lo,a.pivot,hi]) (i) (hit : i ∈ guardTarget a.pivot z) :
        i ∈ g := by
      obtain ⟨z,mc,rfl⟩ := SpineCore.Init.Ends.target live.graph
        (anchor_lane post.near mz) (guardTarget_eq_some.mp hit).2
      have keep : z ∈ retainedCuts x b (obsolete x b a lo hi flip xs) b := retained_mem.mpr ⟨mc,fun _ dead => (guardTarget_eq_some.mp hit).1 (obsolete_owner dead)⟩
      obtain ⟨_,_,_,_,lk,w,e⟩ := post.exterior.cuts _ _ mc
      obtain ⟨⟨l,r⟩,row,head,l0,r1⟩ := post.definitions mc
      cases Option.some.inj (lk.symm.trans head)
      have lift {j q} (mj : j ∈ z.ids) (hq : ext.lookup j = some q) :
          (lowered ext x a lo hi l₀ c n).lookup j = some q := by
        exact (post.flip_preserves rd (List.mem_flatMap.mpr ⟨_,Cut.both mc,mj⟩)).trans hq
      obtain ⟨_,_,out,_⟩ := drop.pins live.graph keep
        ⟨⟨lift (by simp [Cut.ids]) l,lift (by simp [Cut.ids]) r⟩,_,
          lift List.mem_cons_self head,l0,r1,w,e⟩
      exact Finmap.mem_of_lookup_eq_some out
    exact repoint_exec sp (same.symm ▸ cand) rfl rfl (access (by simp)) (access (by simp))
  obtain ⟨t,go,out,save⟩ := go
  have two : (repoint.toRoutine 0).Runs y t 20 y.size := (Step.sound _ 0 go).1.mono (by decide) le_rfl
  refine ⟨t,(Routine.seq_runs 19 one two).mono le_rfl (max_le le_rfl le_rfl),out,?_,
    fun i m => (save i (by omega)).trans (keep i m)⟩
  rw [Store.size,Store.size,out.size,sp.size,repaired,retarget_keys]

end DCH.Unified.Merger.SpineFront

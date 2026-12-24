module
public import DCH.Unified.Merger.DisjointCoreWindow.QueueInput
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace WindowQueue

def Rows (g : Heap) : List SiteData → Prop
  | [] => True
  | z::zs => (∃ p q, g.lookup z.addr = some
      (siteRow z p q .nil .nil (front (zs.map SiteData.addr))) ∧
      g.lookup z.lo.addr = some (boundRow z.lo) ∧ g.lookup z.hi.addr = some (boundRow z.hi)) ∧
    Rows g zs

variable {x : Data} {t : Store R_win 10} {h g f : Heap} {xs : List ℕ} {zs : List SiteData}

theorem Linked.result (log : Linked h g xs) (ready : ∀ z ∈ zs, Ready h z)
    (ids : zs.map SiteData.addr = xs) : Rows g zs := by
  have read (z) (m : z ∈ zs) :
      (∃ p q next, g.lookup z.addr = some (siteRow z p q .nil .nil next)) ∧
      ∀ b ∈ [z.lo,z.hi], g.lookup b.addr = some (boundRow b) := by
    obtain ⟨⟨p,q,rd⟩,bounds⟩ := ready _ m
    obtain ⟨next,lk⟩ := log.rows _ (ids ▸ List.mem_map_of_mem m) _ rd
    constructor
    · refine ⟨p,q,next,lk.trans ?_⟩
      congr 1;funext j;fin_cases j <;> rfl
    intro b e
    refine (log.away _ ?_).trans (bounds b e)
    rw [← ids]
    intro hit
    obtain ⟨u,n,eq⟩ := List.mem_map.mp hit
    obtain ⟨_,_,old⟩ := (ready u n).header
    rw [eq,bounds b e] at old
    have diff := congrFun (Option.some.inj old) 6
    change Word.nil = Word.scalar _ at diff
    contradiction
  have walk := log.chain
  rw [← ids] at walk
  clear ids ready
  induction zs with
  | nil => trivial
  | cons z zs ih =>
    obtain ⟨⟨p,q,next,rd⟩,bounds⟩ := read _ List.mem_cons_self
    obtain ⟨⟨_,lk,eq⟩,rest⟩ := walk
    obtain rfl := Option.some.inj (lk.symm.trans rd)
    change next = front (zs.map SiteData.addr) at eq
    rw [eq] at rd
    exact ⟨⟨_,_,rd,bounds _ (by simp),bounds _ (by simp)⟩,
      ih (fun _ m => read _ (.tail _ m)) rest⟩

theorem Linked.exterior (log : Linked h g xs) {lists : Lists} (paths : Chains h lists) :
    Chains g lists := by
  have at_ (i : ℕ) (j : Fin 10) (ne : j ≠ 9) (row : Row) (rd : h.lookup i = some row) :
      ∃ w, g.lookup i = some w ∧ w j = row j := by
    by_cases m : i ∈ xs
    · obtain ⟨_,lk⟩ := log.rows _ m _ rd
      exact ⟨_,lk,Function.update_of_ne ne ..⟩
    exact ⟨_,(log.away _ m).trans rd,rfl⟩
  exact ⟨fun b => ⟨(paths.path b).1.move (fun i _ => at_ i 1 (by decide)),
    (paths.path b).2.move (fun i _ => at_ i 0 (by decide))⟩,paths.unique⟩

theorem build_price : (build sitePorts).cost ≤ 1250 ∧ (build sitePorts).allocs = 0 := by decide

theorem build_runs (input : QueueInput x t h) (sp : Split t.heap h f) :
    ∃ y g zs, ((build sitePorts).toRoutine 0).Runs (windowBank t) y 1250 t.size ∧
      Split y.heap g f ∧ Linked h g (zs.map SiteData.addr) ∧ zs.Perm (queueSites x t) ∧
      Rows g zs ∧ y.reg 1 = front (zs.map SiteData.addr) ∧ keep (windowBank t) y := by
  have valid (j) (m : j ∈ sitePorts) : (windowBank t).reg j = .nil ∨
      ∃ i ∈ h, (windowBank t).reg j = .ptr i := by
    rcases input.loaded j m with nil|⟨i,mi,eq⟩
    · exact .inl nil
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mi
    obtain ⟨_,_,rd⟩ := (input.rows z mz).header
    exact .inr ⟨_,Finmap.mem_of_lookup_eq_some rd,eq⟩
  obtain ⟨y,g,ids,ev,part,log,mem,_,hd,save⟩ := build_exec sp ports_safe valid
  have perm : ids.Perm ((queueSites x t).map SiteData.addr) := by
    apply (List.perm_ext_iff_of_nodup log.nd input.nd).mpr
    intro i
    rw [mem]
    refine ⟨?_,input.selected i⟩
    intro m
    obtain ⟨j,mj,eq⟩ := List.mem_map.mp m
    rcases input.loaded j mj with nil|⟨k,mk,rd⟩
    · rw [nil] at eq;contradiction
    exact Word.ptr.inj (rd.symm.trans eq) ▸ mk
  obtain ⟨zs,eq,order⟩ : ∃ zs : List SiteData, ids = zs.map SiteData.addr ∧ zs.Perm (queueSites x t) := by
    change Relation.Comp (fun l q => l = List.map SiteData.addr q) List.Perm ids (queueSites x t)
    rw [List.eq_map_comp_perm];exact perm
  subst ids
  have run := (FingerTree24Mut.Step.sound _ 0 ev).1
  rw [build_price.2,Nat.add_zero] at run
  exact ⟨y,g,zs,run.mono build_price.1 le_rfl,part,log,order,
    log.result (fun _ m => input.rows _ (order.subset m)) rfl,hd,save⟩

end WindowQueue

end DCH.Unified.Merger.DisjointCoreWindow

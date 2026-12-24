module
public import DCH.Unified.Merger.DisjointCoreWindow.ArchiveRoot
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

namespace ArchivePath

def exteriorIds (s : Store R_win 10) (x : Data) : Lists :=
  fun b => (exterior s (x.archive b)).map SiteData.addr

structure Detached (x : Data) (r : ℕ) (k w : Heap) (s : Store R_win 10) : Prop where
  log : ∃ g, Trail k (archives x) g (exteriorIds s x) ∧
    w = g.insert r (writeHeads (headerRow x) (exteriorIds s x))
  chains : Chains w (exteriorIds s x)
  root : w.lookup r = some (writeHeads (headerRow x) (exteriorIds s x))
  keys : w.keys = k.keys
  same : ∀ i, i ≠ r → i ∉ both (archives x) → w.lookup i = k.lookup i

variable {x : Data} {r : ℕ} {h g k f : Heap} {base tab : IncidentTable}
  {dead : Finset ℕ} {s : Store R_win 10}

theorem detached_of_chains (graph : Graph x r h) (chains : Chains k (archives x))
    (header : k.lookup r = some (headerRow x))
    {w : Heap} (tr : Trail k (archives x) w (exteriorIds s x)) :
    Detached x r k (w.insert r (writeHeads (headerRow x) (exteriorIds s x))) s := by
  have c := tr.chains chains
  have mem := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some header)
  have off (b) (i) (m : i ∈ exteriorIds s x b) : i ≠ r := fun e =>
    root_out graph (e ▸ tr.sub (member_iff.mpr ⟨b,m⟩))
  refine ⟨⟨w,tr,rfl⟩,⟨fun b => ?_,c.unique⟩,Finmap.lookup_insert _,?_,?_⟩
  · exact ⟨(c.path b).1.move fun i m _ lk => ⟨_,(Finmap.lookup_insert_of_ne _ (off b i m)).trans lk,rfl⟩,
      (c.path b).2.move fun i m _ lk =>
        ⟨_,(Finmap.lookup_insert_of_ne _ (off b i (List.mem_reverse.mp m))).trans lk,rfl⟩⟩
  · rw [keys_insert_eq,tr.keys,Finset.insert_eq_of_mem mem]
  exact fun i ne m => (Finmap.lookup_insert_of_ne _ ne).trans (tr.same i m)

theorem trim_price : trim.cost ≤ 1220 ∧ trim.allocs = 0 := by decide

theorem trim_chains_runs (graph : Graph x r h) (chains : Chains k (archives x))
    (header : k.lookup r = some (headerRow x))
    (sp : Split s.heap k f) (cur : (windowBank s).reg 31 = .ptr r)
    (input : ∀ j ∈ sitePorts, (windowBank s).reg j = .nil ∨
      ∃ i ∈ both (archives x), (windowBank s).reg j = .ptr i) :
    ∃ t w, (trim.toRoutine 0).Runs (windowBank s) t 1220 s.size ∧
      Split t.heap w f ∧ Detached x r k w s ∧ keep (windowBank s) t := by
  let y := windowBank s
  let a := archives x
  let u := ((y.put 0 .nil).put 3 (front (a false))).put 4 (front (a true))
  have start_ : start.exec y = some u := by
    change y.reg 31 = .ptr r at cur
    have lk : y.heap.lookup r = some (headerRow x) := sp.read header
    simp +decide [start,Step.seqList,Step.exec,cur,lk,Store.put,u];rfl
  have save : keep y u := by
    intro j m
    simp [u,Store.put,show j ≠ 0 by omega,show j ≠ 3 by omega,show j ≠ 4 by omega]
  have arg (j) (m : j ∈ sitePorts) : u.reg j = y.reg j := save _ (ports_safe j m)
  obtain ⟨v,w,go,part,tr,top,more⟩ := batch_exec (s:=u) chains sp
    ⟨rfl,rfl,rfl⟩ ports_safe (fun j m => by rw [arg j m];exact input j m)
  have eq : prune (archives x) (sitePorts.map u.reg) = exteriorIds s x := by
    rw [List.map_congr_left arg]
    exact funext (prune_eq s x)
  rw [eq] at tr top
  have root : v.reg 31 = .ptr r := (more 31 (by decide)).trans ((save 31 (by decide)).trans cur)
  obtain ⟨t,run,regs,out⟩ := publish part
    ((tr.same r (root_out graph)).trans header) root top
  have ev : trim.exec y = some t := by rw [trim,Step.exec,start_,Option.bind_some,Step.exec,go];exact run
  have full := (Step.sound _ 0 ev).1
  rw [trim_price.2,Nat.add_zero] at full
  exact ⟨t,_,full.mono trim_price.1 le_rfl,out,detached_of_chains graph chains header tr,fun j m =>
    (congrFun regs j).trans ((more j m).trans (save j m))⟩

theorem trim_runs (live : LiveGraph x r h g base) (log : ReleaseLog x g base ∅ k tab dead)
    (sp : Split s.heap k f) (cur : (windowBank s).reg 31 = .ptr r)
    (input : ∀ j ∈ sitePorts, (windowBank s).reg j = .nil ∨
      ∃ i ∈ both (archives x), (windowBank s).reg j = .ptr i) :
    ∃ t w, (trim.toRoutine 0).Runs (windowBank s) t 1220 s.size ∧
      Split t.heap w f ∧ Detached x r k w s ∧ keep (windowBank s) t :=
  trim_chains_runs live.graph (of_log live log) (root_live live log) sp cur input

end ArchivePath

end DCH.Unified.Merger.DisjointCoreWindow

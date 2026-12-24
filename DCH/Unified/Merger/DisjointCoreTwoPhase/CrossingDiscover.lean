module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.CrossingLoad
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Crossing
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap)
open FingerTree24Mut (Step)
open scoped Classical

variable {s : State} {f : Heap} {z : SiteData} {b : Bool} {c : Contact} {v : Loc}

set_option maxHeartbeats 450000 in
theorem discover_runs {p q l r : Word} (a : Discovery s f z b c v)
    (pos : (low s).reg 0 = .ptr z.addr) (head : f.lookup z.addr = some (siteRow z p q l r))
    (sub : Seed.Contains f s.heap) :
    ∃ u, ((discover b).toRoutine (port 27)).Runs s u 35 (s.size+1) ∧
      u.heap = extend s.heap c b v ∧ saved u = saved (staged s c b) ∧ (low u).reg 0 = .ptr z.addr := by
  let d := boundary z b
  obtain ⟨x,src,_,cache⟩ := a.source
  obtain ⟨y,nbr,adj⟩ := a.neighbor
  obtain ⟨w,bd⟩ := a.bound
  have inc : Seed.Contains (f.erase z.addr) s.heap := by
    intro i row lk
    rw [Finmap.lookup_erase_ne (Finmap.mem_erase.mp (Finmap.mem_of_lookup_eq_some lk)).1] at lk
    exact sub _ _ lk
  have hd : siteRow z p q l r .nil (if b then 3 else 2) = .ptr d.addr := by cases b <;> rfl
  have line : boundRow d w 2 = .ptr c.old.addr := by
    change DCH.Unified.JoinDelete.optPtr ((boundary z b).line.map Line.addr) = _
    rw [a.line];rfl
  let m := ((((s.put (port 3) (.ptr v.cache)).put (port 2) (.ptr v.addr)).put (port 1) (.ptr c.source.addr)).put
    (port 9) (.ptr c.source.cache)).put (port 4) (.ptr d.addr)
  let n := (((m.put (port 5) (.ptr c.old.addr)).put (port 6) (.ptr c.a.cache)).put
    (port 7) (.ptr c.b.cache)).put (port 8) (.scalar 1)
  let k := n.put (port 2) (.ptr (if b then c.b else c.a).addr)
  let u : State := ⟨(staged k c b).reg,extend s.heap c b v⟩
  have target : s.reg (slot (arg 7)) = _ := a.target
  change s.reg (port 0) = _ at pos
  have read : s.heap.lookup d.addr = some (boundRow d w) := inc _ _ bd
  have pre : (endpoints b).exec s = some n := by
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] at adj hd <;>
      simp +decide [endpoints,Step.seqList,Step.exec,Store.put,sub _ _ head,pos,
        sub _ _ src,sub _ _ nbr,sub _ _ a.outsideCache,read,inc _ _ a.edge,hd,line,adj,
        cache,target,a.facing.1,a.facing.2,n,m,cached,cacheRow,lineRow]
  have ev : (discover b).exec s = some u := by
    rw [discover,Step.exec,pre,Option.bind_some]
    apply fill_exec a sub (n:=n) rfl <;> simp +decide [n,m,Store.put]
  refine ⟨u,(Step.sound _ _ ev).1,rfl,?_,?_⟩
  · have eq : saved k = saved s := by
      funext i
      change k.reg (slot i) = _
      simp only [k,n,m,Store.put,Function.update_of_ne (apart _ _)]
      rfl
    funext i
    change (staged k c b).reg (slot i) = (staged s c b).reg (slot i)
    simp only [staged,Store.put,Function.update_apply]
    split_ifs <;> first | rfl | exact congrFun eq _
  change u.reg (port 0) = _
  cases b <;> simp +decide [u,staged,k,n,m,Store.put,pos]

end DCH.Unified.Merger.DisjointCoreTwoPhase.Crossing

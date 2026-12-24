module
public import DCH.Unified.Merger.TwoPhaseEngine.Stage2Input
public import DCH.Unified.Merger.TwoPhaseEngine.WingShoot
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

open ColumnRay CertRefine SymbolicApply DisjointCoreCreate.Anchors
open DisjointCoreTwoPhase.Scan
namespace Wing

open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete (optPtr)

/-- A physical hit records the route as well as both caches. The
shortcut branch only reads the first two fields of the pinned row. -/
inductive Impact (h : Heap) (back : Bool) : Word → Word → Loc → Option Loc → Option ℕ → Prop
  | wall {v a} (last : h.lookup a.addr = some v) (cache : v 2 = .ptr a.cache) :
      Impact h back (.ptr a.addr) (.scalar 1) a none none
  | edge {a b x y r d}
      (loc : h.lookup x.addr = some r) (cache : r 2 = .ptr x.cache) (uncut : r 7 = .nil)
      (next : r (if back then 1 else 3) = .ptr y.addr)
      (other : h.lookup y.addr = some d) (pay : d 2 = .ptr y.cache)
      (order : (a,b) = if back then (x,y) else (y,x)) :
      Impact h back (.ptr x.addr) .nil a (some b) none
  | cut {i r row} (c : Cut)
      (loc : h.lookup i = some r) (owner : r 7 = .ptr c.addr)
      (rd : h.lookup c.addr = some row) (l : row 0 = .ptr c.left.cache)
      (u : row 1 = .ptr c.right.cache) :
      Impact h back (.ptr i) .nil c.left (some c.right) (some c.addr)

variable {s : Splitter.Mem} {back : Bool} {a : Loc} {b : Option Loc} {rt : Option ℕ}
  {i bit : Word} {h g : Heap} {z : SiteData} {p q l r w stop : Word} {d : Line}

theorem Impact.mono (hit : Impact h back i bit a b rt) (inc : Seed.Contains h g) :
    Impact g back i bit a b rt := by
  cases hit with
  | wall lk m => exact .wall (inc _ _ lk) m
  | edge lk m u n d v o => exact .edge (inc _ _ lk) m u n (inc _ _ d) v o
  | cut c lk o rd x y => exact .cut c (inc _ _ lk) o (inc _ _ rd) x y

theorem Impact.resolve_runs (pos : s.reg 3 = i) (flag : s.reg 2 = bit)
    (hit : Impact s.heap back i bit a b rt) :
    ∃ t, ((resolve back).toRoutine 27).Runs s t 25 s.size ∧ t.heap = s.heap ∧
      t.reg 0 = s.reg 0 ∧ t.reg 11 = .ptr a.cache ∧
      t.reg 12 = optPtr (b.map Loc.cache) ∧ t.reg 14 = optPtr rt := by
  suffices ∃ t, (resolve back).exec s = some t ∧ t.heap = s.heap ∧
      t.reg 0 = s.reg 0 ∧ t.reg 11 = .ptr a.cache ∧
      t.reg 12 = optPtr (b.map Loc.cache) ∧ t.reg 14 = optPtr rt by
    obtain ⟨t,ev,out⟩ := this
    exact ⟨t,(Step.sound _ _ ev).1.mono (by cases back <;> decide) (by cases back <;> exact le_rfl),out⟩
  cases hit with
  | wall lk m =>
    simp +decide [resolve,Step.seqList,Step.exec,Store.put,pos,flag,lk,m,optPtr]
  | edge lk m u n d v o =>
    cases back <;> simp only [Bool.false_eq_true,ite_true,ite_false,Prod.mk.injEq] at o n <;>
      obtain ⟨rfl,rfl⟩ := o <;>
      simp +decide [resolve,Step.seqList,Step.exec,Store.put,pos,flag,lk,m,u,n,d,v,optPtr]
  | cut c lk o rd x y =>
    simp +decide [resolve,Step.seqList,Step.exec,Store.put,pos,flag,lk,o,rd,x,y,optPtr]

theorem Impact.commit_runs (pos : s.reg 0 = .ptr z.addr)
    (head : s.heap.lookup z.addr = some (siteRow z p q l r w))
    (bd : s.heap.lookup (boundary z back).addr = some (boundRow (boundary z back) stop))
    (line : (boundary z back).line = some d) (rd : s.heap.lookup d.addr = some (lineRow d))
    (hit : Impact s.heap back (s.reg 3) (s.reg 2) a b rt) :
    ∃ t, (commit back).Runs s t 41 s.size ∧
      t.heap = s.heap.insert d.addr (lineRow (record d a b rt)) := by
  obtain ⟨u,go,h,i,x,y,route⟩ := hit.resolve_runs (s:=s) rfl rfl
  obtain ⟨t,run,heap,_⟩ := writeHit_runs (i.trans pos) (h.symm ▸ head)
    (h.symm ▸ bd) line (h.symm ▸ rd) x y route
  exact ⟨t,(Routine.seq_runs 27 go run).mono le_rfl (max_le le_rfl go.output_size),
    by rw [heap,h]⟩

end Wing
end DCH.Unified.Merger.TwoPhaseEngine

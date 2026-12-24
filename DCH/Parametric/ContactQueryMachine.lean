module

public import DCH.Queries.Machine.ContactMerge
public import DCH.Parametric.VerticalQueryMachine
public import DCH.Queries.Machine.SecondaryCall
import Mathlib.Tactic

/-! Arbitrary-line queries on a represented ticket-bearing interval tree.
Each secondary contributes its candidate before the program chooses which
child to visit. The single loop carries the selected contact in registers. -/

@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ContactQueryMachine
open PointerMachine IntervalTree BTree Sentinels.Symbolic Merger.Physical.BridgeCode Cslib.Algorithms.Lean
open RecordKeys.VerticalPathMachine (Rep nodeId)
open RecordKeys.QueryPageMachine (directory selected query_selected)
open BTree.Addressed.DirectoryMachine (Stored selectChild)
open scoped Classical

abbrev Local := ContactMerge.Mem 4
abbrev Mem (K : ℕ) := PointerMachine.Store (16+K) 4
abbrev Code := Script 16 4

/-- The geometric representation for vertical probes also covers the
unbounded contact probe, which takes the rightmost child of a finite page. -/
private theorem top_probe {α : Type} (d : Directory α) :
    ∃ m : ℝ, ∀ x ≥ m, selectChild (↑x) d = selectChild ⊤ d := by
  induction d with
  | tip c => exact ⟨0,fun _ _ => rfl⟩
  | fork lo hi k l r _ ir =>
    obtain ⟨m,large⟩ := ir
    refine ⟨max m (Sentinels.decode k),fun x hx => ?_⟩
    have hr : ¬ x < Sentinels.decode k := not_lt.mpr ((le_max_right ..).trans hx)
    have earlier := large x ((le_max_left ..).trans hx)
    simp only [selectChild,Addressed.branch,WithTop.coe_lt_coe,decide_eq_true_eq,not_top_lt,hr,↓reduceIte] at *
    rw [earlier]

private theorem next_rep {h : ℕ} {address : ℕ → ℕ} {heap : FingerTree.ReadCode.Block.Heap 4}
    {p : RecordKeys.Page (RecordKeys.Tree h)}
    (all_ : ∀ x : ℝ, Rep address heap h (selected (↑x) p).ret.data) (x : WithTop ℝ) :
    Rep address heap h (selected x p).ret.data := by
  cases x using WithTop.recTopCoe with
  | coe x => exact all_ x
  | top =>
    obtain ⟨m,eq⟩ := top_probe (directory p)
    unfold selected
    rw [←eq m le_rfl]
    exact all_ m

def key (look : ℕ → TimeM ℕ (Option Point)) (q : Point) (a : Option Point) (i : ℕ) :=
  value q (choose q a (look i).ret)

def visits (look : ℕ → TimeM ℕ (Option Point)) (q : Point) :
    (h : ℕ) → RecordKeys.Tree h → Option Point → List ℕ
  | 0,t,_ => [t.1]
  | h+1,t,a => t.1 :: visits look q h (selected (key look q a t.1) t.2.dir).ret.data
      (choose q a (look t.1).ret)

/-- At each selected resident the secondary supplies the same candidate as
the modeled call used by the functional contact algorithm. -/
def Secondary (Q : Routine (16+K) 4) (address : ℕ → ℕ) (heap : FingerTree.ReadCode.Block.Heap 4)
    (q : Point) (look : ℕ → TimeM ℕ (Option Point)) (ids : List ℕ) (time : ℕ → ℕ) (space : ℕ) :=
  ∀ (s : Mem K) i, i∈ids → s.heap=heap → s.base.reg 0=.ptr (address i) →
    s.base.reg 1=.scalar q.1 → s.base.reg 2=.scalar q.2 →
    ∃ t, Q.Runs s t (time i) (s.size+space) ∧ t.heap=s.heap ∧
      PointReply (K:=7) t.base (look i).ret ∧
      ∀ j : Fin 16, j.val=3 ∨ (6≤j.val ∧ j.val≤11) → t.base.reg j=s.base.reg j

/-- Reuse the three-port embedding of the vertical callee. The extra
register of the contact controller lies outside its live inputs. -/
def secondaryLayout (K : ℕ) : Fin (3+K) ↪ Fin (16+K) :=
  (VerticalFold.secondaryLayout K).trans (Fin.castLEEmb (by omega))

private theorem port_pos (j : Fin 3) :
    secondaryLayout K (VerticalFold.smallPort K j) = Fin.castAdd K (Fin.castAdd 13 j) := by
  simp [secondaryLayout,VerticalFold.smallPort]
  rfl

private theorem temp_outside (j : Fin 16) (lo : 3 ≤ j.val) (hi : j.val ≤ 11) (i : Fin (3+K)) :
    secondaryLayout K i ≠ Fin.castAdd K j := by
  refine Fin.addCases (fun k eq => ?_) (fun k eq => ?_) i
  · have e := congrArg Fin.val eq
    simp [secondaryLayout,VerticalFold.secondaryLayout] at e
    omega
  · have e := congrArg Fin.val eq
    simp [secondaryLayout,VerticalFold.secondaryLayout] at e
    omega

/-- Install a finite secondary with the resident handle in port zero and
the query point in ports one and two. The allocator and all record fields
are shared with the outer hierarchy. -/
theorem install_secondary {Q : Routine (3+K) 4} {address : ℕ → ℕ} {heap : FingerTree.ReadCode.Block.Heap 4}
    {q : Point} {look : ℕ → TimeM ℕ (Option Point)} {ids time space}
    (lookup : ∀ (m : PointerMachine.Store (3+K) 4) i, i∈ids → m.heap=heap →
      m.reg (VerticalFold.smallPort K 0)=.ptr (address i) → m.reg (VerticalFold.smallPort K 1)=.scalar q.1 →
      m.reg (VerticalFold.smallPort K 2)=.scalar q.2 →
      ∃ t, Q.Runs m t (time i) (m.size+space) ∧ t.heap=m.heap ∧ VerticalFold.SmallReply t (look i).ret) :
    Secondary (RegisterMap.program Q (secondaryLayout K)) address heap q look ids time space := by
  intro s i hi here ptr x y
  let m := RegisterMap.gather (secondaryLayout K) s
  have input (j : Fin 3) : m.reg (VerticalFold.smallPort K j)=s.base.reg (Fin.castAdd 13 j) := by
    simp only [m,RegisterMap.gather,Function.comp_apply,port_pos,Store.base]
  obtain ⟨t,run,kept,result⟩ := lookup m i hi here ((input 0).trans ptr) ((input 1).trans x) ((input 2).trans y)
  let u := RegisterMap.store (secondaryLayout K) s.reg t
  have go := RegisterMap.runs Q (secondaryLayout K) s.reg run
  rw [show RegisterMap.store (secondaryLayout K) s.reg m=s from RegisterMap.store_gather ..] at go
  have val (j : Fin 3) : u.base.reg (Fin.castAdd 13 j)=t.reg (VerticalFold.smallPort K j) := by
    change RegisterMap.words _ s.reg t.reg (Fin.castAdd K (Fin.castAdd 13 j))=_
    rw [←port_pos,RegisterMap.inside]
  refine ⟨u,go,kept,?_,?_⟩
  · cases r : (look i).ret with
    | none => rw [r] at result;exact (val 0).trans result
    | some p => rw [r] at result;exact ⟨(val 0).trans result.1,(val 1).trans result.2.1,(val 2).trans result.2.2⟩
  · intro j hj
    exact RegisterMap.outside _ _ _ (temp_outside j (by omega) (by omega))

def loadNode : Code := ops [.read 0 0 8,.assignment (.copy 6 1),.assignment (.copy 7 2)]
def stopFlag : Code := ops [.assignment (.clear 3),.assignment (.constant 1 12)]
def continueFlag : Code := ops [.assignment (.clear 3),.assignment (.clear 12)]
def leafStep : Routine 16 4 := .seq 0 ((ContactMerge.merge (F:=4)).code 0) (stopFlag.code 0)
def forkStep : Routine 16 4 := .seq 0 ContactMerge.route (continueFlag.code 0)
def finishStep : Routine 16 4 := .branch (.equal 8 3) leafStep forkStep

def body (Q : Routine (16+K) 4) : Routine (16+K) 4 :=
  .seq (Fin.castAdd K 0) (.seq (Fin.castAdd K 0) ((loadNode.code 0).bank K) Q) (finishStep.bank K)
def loop (Q : Routine (16+K) 4) : Routine (16+K) 4 :=
  .repeatWhile (.equal (Fin.castAdd K 12) (Fin.castAdd K 3)) (Fin.castAdd K 0) (body Q)

def Ready (s : Local) (q : Point) (a : Option Point) :=
  ContactMerge.Acc s a ∧ ContactMerge.Query s q ∧ s.reg 3=.nil ∧ s.reg 12=.nil

private theorem load_run {address : ℕ → ℕ} {heap : FingerTree.ReadCode.Block.Heap 4}
    {look : ℕ → TimeM ℕ (Option Point)} {q ids time space Q} (sec : Secondary (K:=K) Q address heap q look ids time space)
    (s : Mem K) {a : Option Point} (ready : Ready s.base q a)
    {i hdr} (member : i ∈ ids) (here : s.heap=heap) (node : s.base.reg 0=.ptr (address i))
    (rd : heap.lookup (address i) = some hdr) :
    ∃ v, (Routine.seq (Fin.castAdd K 0) ((loadNode.code 0).bank K) Q).Runs s v (7+time i) (s.size+space) ∧
      v.heap=s.heap ∧ ContactMerge.Query v.base q ∧ ContactMerge.Acc v.base a ∧ v.base.reg 3=.nil ∧
      v.base.reg 8=hdr 0 ∧ PointReply (K:=7) v.base (look i).ret := by
  let b := ((s.base.put 8 (hdr 0)).put 1 (s.base.reg 6)).put 2 (s.base.reg 7)
  have read : s.base.heap.lookup (address i) = some hdr := here ▸ rd
  have ev : loadNode.exec s.base = some b := by
    simp [loadNode,ops,Script.exec,Atom.exec,Assignment.eval,b,Store.put,Function.update,node,read]
  have start := (loadNode.code 0).bank_runs s.extra (loadNode.sound 0 ev).1
  rw [Store.extend_base] at start
  let z := b.extend s.extra
  have zb : z.base=b := Store.base_extend ..
  obtain ⟨v,run,kept,result,regs⟩ := sec z i member here (zb ▸ (show b.reg 0 = _ from node))
    (zb ▸ (show b.reg 1=.scalar q.1 from ready.2.1.1)) (zb ▸ (show b.reg 2=.scalar q.2 from ready.2.1.2))
  have held (j : Fin 16) (le : j.val=3 ∨ (6≤j.val ∧ j.val≤11)) : v.base.reg j=b.reg j := by rw [←zb];exact regs j le
  have call := Routine.seq_runs (Fin.castAdd K 0) start run
  refine ⟨v,call.mono (by change 6+1+_ ≤ 7+_;omega) (by change max s.size (s.size+space) ≤ _;omega),
    kept,⟨(held 6 (by decide)).trans ready.2.1.1,(held 7 (by decide)).trans ready.2.1.2⟩,?_,
    (held 3 (by decide)).trans ready.2.2.1,(held 8 (by decide)).trans rfl,result⟩
  cases a with
  | none => exact (held 9 (by decide)).trans ready.1
  | some p => exact ⟨(held 9 (by decide)).trans ready.1.1,(held 10 (by decide)).trans ready.1.2.1,
      (held 11 (by decide)).trans ready.1.2.2⟩

private theorem leaf_run (s : Local) {q a b} (acc : ContactMerge.Acc s a) (reply : PointReply (K:=7) s b)
    (query : ContactMerge.Query s q) (nilreg : s.reg 3=.nil) (done_ : s.reg 8=.nil) :
    ∃ u, finishStep.Runs s u 46 s.size ∧ ContactMerge.Acc u (choose q a b) ∧
      u.reg 12=.scalar 1 ∧ u.reg 3=.nil ∧ u.heap=s.heap := by
  obtain ⟨t,run,ans,_,heap,_,_⟩ := ContactMerge.merge_runs acc reply query
  let u := (t.put 3 .nil).put 12 (.scalar 1)
  have ev : stopFlag.exec t = some u := by simp [stopFlag,ops,Script.exec,Atom.exec,Assignment.eval,u,Store.put]
  have bodyRun := Routine.seq_runs 0 run (stopFlag.sound 0 ev).1
  have test : (Comparison.equal 8 3).target s = some true := by simp [Comparison.target,done_,nilreg]
  have all_ := Routine.branch_runs (P:=leafStep) (Q:=forkStep) test bodyRun
  have sz : t.size=s.size := congrArg (fun h => h.keys.card) heap
  refine ⟨u,all_.mono (by decide) (by rw [sz];simp),?_,rfl,rfl,heap⟩
  cases eq : choose q a b <;> simpa [ContactMerge.Acc,ContactMerge.PointAt,u,Store.put,eq] using ans

private theorem fork_run {α : Type} {handle : Child α → ℕ} {page : Directory α} {addr : ℕ}
    (s : Local) {q a b} (rep : Stored handle s.heap page addr) (root : s.reg 8=.ptr addr)
    (acc : ContactMerge.Acc s a) (reply : PointReply (K:=7) s b) (query : ContactMerge.Query s q) (nilreg : s.reg 3=.nil) :
    let next := choose q a b
    let child := selectChild (value q next) page
    ∃ u, finishStep.Runs s u (47+8*child.time) s.size ∧ Ready u q next ∧ u.reg 0=.ptr (handle child.ret) ∧ u.heap=s.heap := by
  obtain ⟨t,run,ptr,ans,geom,heap⟩ := ContactMerge.route_runs rep root acc reply query
  let u := (t.put 3 .nil).put 12 .nil
  have ev : continueFlag.exec t = some u := by simp [continueFlag,ops,Script.exec,Atom.exec,Assignment.eval,u,Store.put]
  have bodyRun := Routine.seq_runs 0 run (continueFlag.sound 0 ev).1
  have test : (Comparison.equal 8 3).target s = some false := by simp [Comparison.target,root,nilreg]
  have all_ := Routine.branch_runs (P:=leafStep) (Q:=forkStep) test bodyRun
  have sz : t.size=s.size := congrArg (fun h => h.keys.card) heap
  refine ⟨u,all_.mono (by change 41+8*_+1+4+1 ≤ 47+8*_;omega) (by rw [sz];simp),
    ⟨?_,⟨geom.1,geom.2⟩,rfl,rfl⟩,ptr,heap⟩
  cases eq : choose q a b <;> simpa [ContactMerge.Acc,ContactMerge.PointAt,u,Store.put,eq] using ans

def cost (look : ℕ → TimeM ℕ (Option Point)) (q : Point) (time : ℕ → ℕ) :
    (h : ℕ) → RecordKeys.Tree h → Option Point → ℕ
  | 0,t,_ => 60 + time t.1
  | h+1,t,a =>
    let next := choose q a (look t.1).ret
    let child := selected (value q next) t.2.dir
    60 + time t.1 + 8*child.time + cost look q time h child.ret.data next

theorem loop_runs {K : ℕ} (Q : Routine (16+K) 4) (address : ℕ → ℕ)
    (heap : FingerTree.ReadCode.Block.Heap 4) (q : Point) (look : ℕ → TimeM ℕ (Option Point))
    (ids : List ℕ) (time : ℕ → ℕ) (space : ℕ) (sec : Secondary Q address heap q look ids time space)
    (h : ℕ) (t : RecordKeys.Tree h) (a : Option Point) (s : Mem K)
    (rep : Rep address heap h t) (here : s.heap=heap) (ptr : s.base.reg 0 = .ptr (address (nodeId h t)))
    (ready : Ready s.base q a) (allowed : ∀ i∈visits look q h t a, i∈ids) :
    ∃ u, (loop Q).Runs s u (cost look q time h t a) (s.size+space) ∧ u.heap=s.heap ∧
      ContactMerge.Acc u.base (RecordKeys.contact look q h t a).ret := by
  induction h generalizing s a with
  | zero =>
    obtain ⟨hdr,rd,nilfield⟩ := rep
    obtain ⟨v,run,keep,args,acc,z,head,reply⟩ := load_run sec s ready (allowed t.1 List.mem_cons_self) here ptr rd
    obtain ⟨b,last,answer,flag,zero,bh⟩ := leaf_run v.base acc reply args z (head.trans nilfield)
    have fold := finishStep.bank_runs v.extra last
    rw [Store.extend_base] at fold
    let u := b.extend v.extra
    have ub : u.base=b := Store.base_extend ..
    have done_ : (Comparison.equal (Fin.castAdd K 12) (Fin.castAdd K 3)).target u = some false := by
      change some (decide (u.base.reg 12=u.base.reg 3))=_
      simp [ub,flag,zero]
    have go : (Comparison.equal (Fin.castAdd K 12) (Fin.castAdd K 3)).target s=some true := by
      change some (decide (s.base.reg 12=s.base.reg 3))=_
      simp [ready.2.2.1,ready.2.2.2]
    have tail : (loop Q).Runs u u 1 u.size := Routine.while_done done_
    have walk := Routine.while_step go (Routine.seq_runs (Fin.castAdd K 0) run fold) tail
    have vs : v.base.size=s.size := congrArg (fun h => h.keys.card) keep
    have us : u.size=s.size := congrArg (fun h => h.keys.card) (bh.trans keep)
    refine ⟨u,walk.mono ?_ ?_,bh.trans keep, ub ▸ answer⟩
    · change 7+_+1+46+2+1 ≤ 60+time t.1
      omega
    · change max (max s.size (max (s.size+space) v.base.size)) (max u.size u.size) ≤ _
      rw [us,vs];omega
  | succ h ih =>
    let next := choose q a (look t.1).ret
    let c := selected (value q next) t.2.dir
    obtain ⟨hdr,pg,rd,down,page,children⟩ := rep
    obtain ⟨v,run,keep,args,acc,z,head,reply⟩ := load_run sec s ready (allowed t.1 List.mem_cons_self) here ptr rd
    have repPage : Stored (fun c => address (nodeId h c.data)) v.base.heap (directory t.2.dir) pg := by
      change Stored _ v.heap _ _
      rw [keep,here]
      exact page
    obtain ⟨b,step,ready',cursor,bh⟩ := fork_run v.base repPage (head.trans down) acc reply args z
    have routing := finishStep.bank_runs v.extra step
    rw [Store.extend_base] at routing
    let u := b.extend v.extra
    have ub : u.base=b := Store.base_extend ..
    have uh : u.heap=s.heap := bh.trans keep
    have allowed' : ∀ i∈visits look q h c.ret.data next, i∈ids :=
      fun i hi => allowed i (List.mem_cons_of_mem _ hi)
    obtain ⟨w,tail,wh,out⟩ := ih c.ret.data next u (next_rep children _) (uh.trans here) (ub ▸ cursor)
      (ub ▸ ready') allowed'
    have go : (Comparison.equal (Fin.castAdd K 12) (Fin.castAdd K 3)).target s=some true := by
      change some (decide (s.base.reg 12=s.base.reg 3))=_
      simp [ready.2.2.1,ready.2.2.2]
    have walk := Routine.while_step go (Routine.seq_runs (Fin.castAdd K 0) run routing) tail
    have vs : v.base.size=s.size := congrArg (fun h => h.keys.card) keep
    have us : u.size=s.size := congrArg (fun h => h.keys.card) uh
    refine ⟨w,walk.mono ?_ ?_,wh.trans uh,?_⟩
    · change 7+time t.1+1+(47+8*c.time)+2+cost look q time h c.ret.data next ≤
        60+time t.1+8*c.time+cost look q time h c.ret.data next
      omega
    · change max (max s.size (max (s.size+space) v.base.size)) (max u.size (u.size+space)) ≤ _
      rw [us,vs];omega
    · have eq := (query_selected (value q next) (fun t => RecordKeys.contact look q h t next) t.2.dir).1
      change ContactMerge.Acc w.base (t.2.dir.query _ _).ret
      rw [eq]
      exact out

theorem cost_bound (look : ℕ → TimeM ℕ (Option Point)) (q : Point) (time : ℕ → ℕ)
    (C : ℕ) (h : ℕ) (t : RecordKeys.Tree h) (a : Option Point)
    (bounded : ∀ i∈visits look q h t a, time i ≤ C*((look i).time+1)) :
    cost look q time h t a ≤ (C+68)*(RecordKeys.contact look q h t a).time := by
  induction h generalizing a with
  | zero =>
    have := bounded t.1 List.mem_cons_self
    change 60+time t.1 ≤ (C+68)*((look t.1).time+2)
    nlinarith
  | succ h ih =>
    let next := choose q a (look t.1).ret
    let child := selected (value q next) t.2.dir
    let rest := RecordKeys.contact look q h child.ret.data next
    let branch := t.2.dir.query (fun k => decide (value q next<↑k)) (fun s => RecordKeys.contact look q h s next)
    have head := bounded t.1 List.mem_cons_self
    have sub := ih child.ret.data next (fun i hi => bounded i (List.mem_cons_of_mem _ hi))
    have eq : branch.time + 40 = rest.time + 40*child.time :=
      (query_selected (value q next) _ t.2.dir).2
    have positive {α : Type} (d : Directory α) : 1 ≤ (selectChild (value q next) d).time := by
      cases d with
      | tip => exact le_rfl
      | fork => exact Nat.le_add_right 1 _
    have nonzero : 1 ≤ child.time := positive _
    have lr : rest.time ≤ branch.time := by omega
    have price : 8*child.time+68*rest.time ≤ 68+68*branch.time := by omega
    change 60+time t.1+8*child.time+_ ≤ (C+68)*((look t.1).time+1+branch.time)
    change _ ≤ (C+68)*rest.time at sub
    nlinarith [Nat.mul_le_mul_left C lr]

def start : Code := ops [.assignment (.copy 1 6),.assignment (.copy 2 7),
  .assignment (.clear 9),.assignment (.clear 3),.assignment (.clear 12)]
def returnAnswer : Code := ops [.assignment (.copy 9 0),.assignment (.copy 10 1),.assignment (.copy 11 2)]
def dispatch (Q : Routine (16+K) 4) : Routine (16+K) 4 :=
  .branch (.equal (Fin.castAdd K 0) (Fin.castAdd K 3)) (.skip _ _) (loop Q)
def program (Q : Routine (16+K) 4) : Routine (16+K) 4 :=
  .seq (Fin.castAdd K 0) ((start.code 0).bank K) (.seq (Fin.castAdd K 0) (dispatch Q) ((returnAnswer.code 0).bank K))

def rootVisits (look : ℕ → TimeM ℕ (Option Point)) (q : Point) : RecordKeys.Root → List ℕ
  | .empty => []
  | .live h t => visits look q h t none

abbrev low (s : Local) : RecordKeys.VerticalPathMachine.Mem := s.base (R:=8) (K:=8)

theorem query {K : ℕ} (Q : Routine (16+K) 4) (s : Mem K) (address : ℕ → ℕ)
    (rt : RecordKeys.Root) (q : Point) (look : ℕ → TimeM ℕ (Option Point)) (time : ℕ→ℕ) (space C : ℕ)
    (sec : Secondary Q address s.heap q look (rootVisits look q rt) time space)
    (bounded : ∀ i∈rootVisits look q rt, time i ≤ C*((look i).time+1))
    (rep : RecordKeys.VerticalPathMachine.RootRep address (low s.base) rt)
    (point : s.base.reg 1=.scalar q.1 ∧ s.base.reg 2=.scalar q.2) :
    let ref := rt.contact look q none
    ∃ u, (program Q).Runs s u (20+(C+68)*ref.time) (s.size+space) ∧ u.heap=s.heap ∧
      PointReply (K:=7) u.base ref.ret := by
  let b := ((((s.base.put 6 (s.base.reg 1)).put 7 (s.base.reg 2)).put 9 .nil).put 3 .nil).put 12 .nil
  have ev : start.exec s.base = some b := by simp [start,ops,Script.exec,Atom.exec,Assignment.eval,b,Store.put,Function.update]
  have init := (start.code 0).bank_runs s.extra (start.sound 0 ev).1
  rw [Store.extend_base] at init
  let z := b.extend s.extra
  have zb : z.base=b := Store.base_extend ..
  have ready : Ready z.base q none := zb ▸ ⟨rfl,⟨point.1,point.2⟩,rfl,rfl⟩
  have atRoot : z.base.reg 0=s.base.reg 0 := zb ▸ rfl
  have zh : z.heap=s.heap := rfl
  have body_ : ∃ t, (dispatch Q).Runs z t (1+(C+68)*(rt.contact look q none).time) (s.size+space) ∧
      t.heap=s.heap ∧ ContactMerge.Acc t.base (rt.contact look q none).ret := by
    cases rt with
    | empty =>
      have eq : z.base.reg 0=.nil := atRoot.trans rep
      have yes : (Comparison.equal (Fin.castAdd K 0) (Fin.castAdd K 3)).target z=some true := by
        change some (decide (z.base.reg 0=z.base.reg 3))=_
        simp [eq,ready.2.2.1]
      have go := Routine.branch_runs (P:=Routine.skip _ _) (Q:=loop Q) yes (Routine.skip_runs z)
      exact ⟨z,go.mono (by omega) (by change max s.size s.size ≤ _;omega),zh,ready.1⟩
    | live h t =>
      obtain ⟨ptr,stored⟩ := rep
      have cur : z.base.reg 0=.ptr (address (nodeId h t)) := atRoot.trans ptr
      have no : (Comparison.equal (Fin.castAdd K 0) (Fin.castAdd K 3)).target z=some false := by
        change some (decide (z.base.reg 0=z.base.reg 3))=_
        simp [cur,ready.2.2.1]
      obtain ⟨v,call,heap,answer⟩ := loop_runs Q address s.heap q look _ time space sec h t none z stored zh cur ready (fun _ hi => hi)
      have go := Routine.branch_runs (P:=Routine.skip _ _) (Q:=loop Q) no call
      have cap := cost_bound look q time C h t none bounded
      refine ⟨v,go.mono ?_ (by change max s.size (s.size+space) ≤ _;omega),heap,answer⟩
      change cost look q time h t none+1 ≤ 1+(C+68)*(RecordKeys.contact look q h t none).time
      omega
  obtain ⟨t,call,held,ans⟩ := body_
  let f := ((t.base.put 0 (t.base.reg 9)).put 1 (t.base.reg 10)).put 2 (t.base.reg 11)
  have ret : returnAnswer.exec t.base = some f := by simp [returnAnswer,ops,Script.exec,Atom.exec,Assignment.eval,f,Store.put,Function.update]
  have finish := (returnAnswer.code 0).bank_runs t.extra (returnAnswer.sound 0 ret).1
  rw [Store.extend_base] at finish
  let u := f.extend t.extra
  have uf : u.base=f := Store.base_extend ..
  have reply : PointReply (K:=7) f (rt.contact look q none).ret := by
    cases pos : (rt.contact look q none).ret with
    | none => rw [pos] at ans;exact ans
    | some p => rw [pos] at ans;exact ⟨ans.1,ans.2.1,ans.2.2⟩
  have calls := Routine.seq_runs (Fin.castAdd K 0) init (Routine.seq_runs (Fin.castAdd K 0) call finish)
  have size : t.base.size=s.size := congrArg (fun h => h.keys.card) held
  refine ⟨u,calls.mono ?_ ?_,held,uf ▸ reply⟩
  · change 10+1+(1+(C+68)*_+1+6) ≤ 20+(C+68)*_
    omega
  · change max s.size (max (s.size+space) t.base.size) ≤ _
    rw [size];omega

/-- For a represented symbolic epoch, the returned line gives the
full-set right bound whenever the query line has a feasible parameter. -/
theorem query_epoch {K H D j} {hp : Parametric.Heap H D} {S tag epoch}
    (geom : QueryRep j hp.toVerticalHeap S tag epoch) (Q : Routine (16+K) 4) (s : Mem K)
    (q : Point) (address : ℕ → ℕ) (time : ℕ → ℕ) (space C : ℕ)
    (rep : RecordKeys.VerticalPathMachine.RootRep address (low s.base) (RecordKeys.Root.named tag epoch.tree.root))
    (point : s.base.reg 1=.scalar q.1 ∧ s.base.reg 2=.scalar q.2)
    (sec : let look := fun i => hp.contact (epoch.db.heaps i).heap q
      Secondary Q address s.heap q look (rootVisits look q (RecordKeys.Root.named tag epoch.tree.root)) time space)
    (clocks : let look := fun i => hp.contact (epoch.db.heaps i).heap q
      ∀ i∈rootVisits look q (RecordKeys.Root.named tag epoch.tree.root), time i ≤ C*((look i).time+1)) :
    let T := 40*((36*hp.factor+13)*j)
    ∃ u ans, (program Q).Runs s u (20+(C+68)*T) (s.size+space) ∧ u.heap=s.heap ∧
      PointReply (K:=7) u.base ans ∧ ((Envelope.activity S q).Nonempty → BoundAnswer S q ans) := by
  let look := fun i => hp.contact (epoch.db.heaps i).heap q
  let rt := RecordKeys.Root.named tag epoch.tree.root
  let ref := rt.contact look q none
  have cert := geom.contact q
  rw [←RecordKeys.Root.contact_named tag] at cert
  obtain ⟨out,bound⟩ := cert
  obtain ⟨u,run,heap,ans⟩ := query Q s address rt q look time space C sec clocks rep point
  exact ⟨u,ref.ret,run.mono (Nat.add_le_add_left (Nat.mul_le_mul_left _ bound) _) le_rfl,heap,ans,out⟩

end DCH.Primal.Physical.ContactQueryMachine

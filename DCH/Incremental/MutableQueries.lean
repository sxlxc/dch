module

public import DCH.Incremental.TimeTestMachine
public import DCH.Queries.Machine.SecondaryCall
import all Batteries.Recycling.RBTree.Basic
import Mathlib.Tactic

/-! Vertical and contact queries on a resident mutable upper-chain tree.
Both routines use the three ordinary query ports. Each query returns
the whole heap unchanged, including every row of other resident indexes. -/
@[expose] public section
noncomputable section
namespace DCH.Incremental.MutableQueries
open PointerMachine Merger Merger.Physical.BridgeCode RBTree RBNode Columns.TreeMachine BoundaryMachine NeighborPayload
open IntervalTree (DirectionalAnswer BoundAnswer)
open IntervalTree.BTree.Addressed.DirectoryMachine (Ratio)
open Primal.Physical.VerticalFold (SmallReply smallPort)
open FingerTree.ReadCode.Block (Heap)
open scoped Classical
abbrev Tree := Columns.TreeMachine.Tree

structure Rep (read : Word → Merger.Neighbors) (t : Tree) (h : Heap 4) (S : Finset Point) : Prop where
  stored : Columns.TreeMachine.Stored h t
  geometry : Incremental.Rep (contents read t) S
  payloads : t.All (fun v => Resident h v.data (read v.data))

theorem contents_member (read : Word → Merger.Neighbors) (t : Tree) (v : Entry) (hv : v ∈ t) :
    read v.data ∈ contents read t := by
  induction t with
  | nil => cases hv
  | node c l w r il ir =>
    rcases mem_node.mp hv with rfl | h | h
    · exact mem_node.mpr (.inl rfl)
    · exact mem_node.mpr (.inr (.inl (il h)))
    · exact mem_node.mpr (.inr (.inr (ir h)))

theorem Rep.situated {h t S read} (rep : Rep read t h S) :
    t.All (fun v => situated h read v.data) := by
  apply All_def.mpr
  exact fun v hv => ⟨All_def.mp rep.payloads v hv,S,rep.geometry.valid _ (contents_member read t v hv)⟩

theorem pick_member {last test} (t : Tree) {w} (hit : pick last test t=some w) :
    ∃ v∈t,w=v.data := by
  induction t with
  | nil => cases hit
  | node c l v r il ir =>
    have lm (eq : pick last test l=some w) : ∃ z∈RBNode.node c l v r,w=z.data := by
      obtain ⟨z,h,val⟩ := il eq;exact ⟨z,mem_node.mpr (.inr (.inl h)),val⟩
    have rm (eq : pick last test r=some w) : ∃ z∈RBNode.node c l v r,w=z.data := by
      obtain ⟨z,h,val⟩ := ir eq;exact ⟨z,mem_node.mpr (.inr (.inr h)),val⟩
    have here (eq : v.data=w) : ∃ z∈RBNode.node c l v r,w=z.data := ⟨v,mem_node.mpr (.inl rfl),eq.symm⟩
    cases last <;> cases e : test v.data <;> simp [pick,e] at hit
    · exact rm hit
    · cases h : pick false test l <;> simp [h] at hit
      · exact here hit
      · exact lm (hit ▸ h)
    · exact lm hit
    · cases h : pick true test r <;> simp [h] at hit
      · exact here hit
      · exact rm (hit ▸ h)

def prepare : Code := ops [.assignment (.copy 1 12),.assignment (.copy 2 13),.assignment (.clear 15)]
def prepared (s : Mem) := ((s.put 12 (s.reg 1)).put 13 (s.reg 2)).put 15 .nil

def respond : Code := .branch (.equal 3 15) (assign (.clear 0))
  (ops [.read 3 0 1,.read 3 1 2,.assignment (.constant 0 0)])

private theorem respond_exec (s : Mem) (o : Option Point) (rep : AtOption s.heap (s.reg 3) o) (zero : s.reg 15=.nil) :
    ∃ u,respond.exec s=some u ∧ u.heap=s.heap ∧ SmallReply (K:=13) u o := by
  cases o with
  | none =>
    change s.reg 3=.nil at rep
    exact ⟨s.put 0 .nil,by simp [respond,Script.exec,Comparison.target,rep,zero,assign,Atom.exec,Assignment.eval],rfl,rfl⟩
  | some q =>
    obtain ⟨a,row,word,rd,x,y⟩ := rep
    let u := ((s.put 1 (.scalar q.1)).put 2 (.scalar q.2)).put 0 (.scalar 0)
    exact ⟨u,by simp [respond,ops,Script.exec,Atom.exec,Assignment.eval,Comparison.target,word,zero,rd,x,y,u,Store.put],rfl,rfl,rfl,rfl⟩

def lookup (cmd : Code) : Routine 16 4 := .seq 0 (prepare.code 0) (.seq 0 (search true cmd) (respond.code 0))
def rate (cmd : Code) := prepare.cost+beginSearch.cost+(visit true cmd).cost+respond.cost+8

theorem lookup_path {cmd : Code} {read : Word → Merger.Neighbors} {pred : Merger.Neighbors → Bool} {S : Finset Point} {t : Tree}
    (s : Mem) (rep : Rep read t s.heap S) (ptr : s.reg 0=root t)
    (test : Test cmd s.heap (prepared s).reg (situated s.heap read) (pred ∘ read)) :
    let ans := ((boundary true pred (contents read t)).1.map Merger.Neighbors.point)
    ∃ u,(lookup cmd).Runs s u (rate cmd*(boundary true pred (contents read t)).2) s.size ∧
      u.heap=s.heap ∧ SmallReply (K:=13) u ans := by
  let m := prepared s
  have prep : prepare.exec s=some m := rfl
  obtain ⟨b,run,heap,word,args⟩ := search_path test rfl true t m rfl (fun _ _ => rfl) rep.stored rep.situated ptr
  let best := pick true (pred ∘ read) t
  have eq := pick_spec true read pred t
  change best.map read=_ at eq
  let ans := (boundary true pred (contents read t)).1.map Merger.Neighbors.point
  have point : AtOption b.heap (b.reg 3) ans := by
    rw [word,heap]
    change AtOption s.heap (best.getD .nil) _
    dsimp only [ans]
    rw [←eq]
    cases e : best with
    | none => rfl
    | some w =>
      obtain ⟨v,mem,rfl⟩ := pick_member t e
      exact (All_def.mp rep.payloads v mem).point
  obtain ⟨u,ev,mem,reply⟩ := respond_exec b ans point (args 15 (by decide))
  have whole := Routine.seq_runs 0 (prepare.sound 0 prep).1 (Routine.seq_runs 0 run (respond.sound 0 ev).1)
  refine ⟨u,whole.mono ?_ ?_,mem.trans heap,reply⟩
  · rw [←visits_model]
    unfold rate
    nlinarith only [Nat.zero_le ((prepare.cost+beginSearch.cost+respond.cost+6)*visits true (pred ∘ read) t)]
  · have bs : b.size=s.size := congrArg (fun h => h.keys.card) heap
    change max s.size (max s.size b.size)≤s.size;simp [bs]

theorem lookup_runs {cmd : Code} {read : Word → Merger.Neighbors} {pred : Merger.Neighbors → Bool} {S : Finset Point} {t : Tree}
    (s : Mem) (rep : Rep read t s.heap S) (ptr : s.reg 0=root t)
    (test : Test cmd s.heap (prepared s).reg (situated s.heap read) (pred ∘ read)) :
    let ans := ((boundary true pred (contents read t)).1.map Merger.Neighbors.point)
    ∃ u,(lookup cmd).Runs s u (rate cmd*(2*logBudget S.card+1)) s.size ∧
      u.heap=s.heap ∧ SmallReply (K:=13) u ans := by
  obtain ⟨u,run,mem,reply⟩ := lookup_path s rep ptr test
  have depth := rep.geometry.depth_le
  have lg := Nat.log_le_clog 2 (S.card+1)
  rw [←Nat.log2_eq_log_two] at lg
  have path := boundary_cost true pred (contents read t)
  refine ⟨u,run.mono (Nat.mul_le_mul_left _ ?_) le_rfl,mem,reply⟩
  unfold logBudget;omega

theorem contact_path {S t read} (s : Mem) (rep : Rep read t s.heap S) (ptr : s.reg 0=root t)
    (q : Point) (x : s.reg 1=.scalar q.1) (y : s.reg 2=.scalar q.2) :
    let result := contact (contents read t) q
    ∃ u,(lookup (endpointTest true)).Runs s u (rate (endpointTest true)*result.time) s.size ∧
      u.heap=s.heap ∧ SmallReply (K:=13) u result.ret := by
  obtain ⟨u,run,mem,reply⟩ := lookup_path (pred:=keep true q) s rep ptr (endpoint_test _ _ q true read rfl x y)
  exact ⟨u,run.mono (Nat.mul_le_mul_left _ (Nat.le_succ _)) le_rfl,mem,reply⟩

theorem vertical_path {S t read} (s : Mem) (rep : Rep read t s.heap S) (ptr : s.reg 0=root t)
    (q : Ratio) (num : s.reg 1=.scalar q.num) (den : s.reg 2=.scalar q.den) :
    let result := seek (contents read t) q.value
    ∃ u,(lookup timeTest).Runs s u (rate timeTest*result.time) s.size ∧
      u.heap=s.heap ∧ SmallReply (K:=13) u (result.ret.map Prod.fst) := by
  let pred := fun v : Merger.Neighbors => decide ((q.value : WithTop ℝ)<expiry v)
  obtain ⟨u,run,mem,reply⟩ := lookup_path (pred:=pred) s rep ptr (time_test _ _ q read rfl num den)
  refine ⟨u,run.mono (Nat.mul_le_mul_left _ (Nat.le_succ _)) le_rfl,mem,?_⟩
  simpa [seek,pred,Option.map_map,Function.comp_def] using reply

theorem contact_runs {S t read} (s : Mem) (rep : Rep read t s.heap S) (ptr : s.reg 0=root t)
    (q : Point) (x : s.reg 1=.scalar q.1) (y : s.reg 2=.scalar q.2) :
    ∃ u ans,(lookup (endpointTest true)).Runs s u (rate (endpointTest true)*(2*logBudget S.card+1)) s.size ∧
      u.heap=s.heap ∧ SmallReply (K:=13) u ans ∧ ((Envelope.activity S q).Nonempty → BoundAnswer S q ans) := by
  obtain ⟨u,run,mem,reply⟩ := lookup_runs (pred:=keep true q) s rep ptr (endpoint_test _ _ q true read rfl x y)
  exact ⟨u,_,run,mem,reply,contact_ok rep.geometry q⟩

theorem vertical_runs {S t read} (s : Mem) (rep : Rep read t s.heap S) (ptr : s.reg 0=root t)
    (q : Ratio) (num : s.reg 1=.scalar q.num) (den : s.reg 2=.scalar q.den) :
    ∃ u ans,(lookup timeTest).Runs s u (rate timeTest*(2*logBudget S.card+1)) s.size ∧
      u.heap=s.heap ∧ SmallReply (K:=13) u ans ∧ DirectionalAnswer S q.value ans := by
  let pred := fun v : Merger.Neighbors => decide ((q.value : WithTop ℝ)<expiry v)
  obtain ⟨u,run,mem,reply⟩ := lookup_runs (pred:=pred) s rep ptr (time_test _ _ q read rfl num den)
  let T := contents read t
  have ans : (seek T q.value).ret.map Prod.fst=(boundary true pred T).1.map Merger.Neighbors.point := by
    simp [seek,pred,Option.map_map,Function.comp_def]
  refine ⟨u,_,run,mem,reply,?_⟩
  rw [←ans]
  have ok := (seek_correct rep.geometry q.value).1
  cases v : (seek T q.value).ret with
  | none => exact ok.vacant.mp v
  | some a =>
    obtain ⟨b,rfl⟩ := ok.answer _ v
    exact ⟨b.stored,b.rightActive⟩

end DCH.Incremental.MutableQueries

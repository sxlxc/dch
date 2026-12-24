module
public import DCH.Unified.Merger.Splitter.ProbeWalk
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.Splitter
open PointerMachine FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut
open scoped Classical

open OracleArray.ProbeTree
open OracleArray.ProbeTree.Interval

/-- Sentinel zero is nil, the right sentinel is the scalar one. All
interior positions denote the actual addresses from the mutable tree. -/
def leafAddr (xs : List FingerTree24Mut.Item) (i : ℕ) : Word :=
  if i = 0 then .nil else
    ((xs[i-1]?).map fun x => Word.ptr x.addr).getD (.scalar 1)

theorem leafAddr_item {xs : List FingerTree24Mut.Item} {i : ℕ}
    (lo : 0 < i) (hi : i ≤ xs.length) :
    leafAddr xs i = .ptr (xs[i-1]'(by omega)).addr := by
  simp [leafAddr,lo.ne',List.getElem?_eq_getElem (by omega : i-1 < xs.length)]

def queryRoutine (colorRoutine : Code) : Code :=
  Routine.seq 27 (Scan.scanRoutine colorRoutine) (Assignment.routine (.copy 26 24) 10)

variable {n : ℕ} {c d : ProtectedColoring n} {xs : List FingerTree24Mut.Item}
    {test : Word → Bool × Bool} {s : Mem} {color : Code} {cost : ℕ}

theorem finiteMarks (len : xs.length = n)
    (marks : Junction.Marks n (leafAddr xs) test d) (f : OracleArray.Oracle d) :
    ∀ i, test (leafAddr xs i) = f.read i := by
  intro i
  rw [f.correct]
  by_cases small : i ≤ n+1
  · exact marks i small
  have high (j : ℕ) (hj : n < j) : leafAddr xs j = .scalar 1 := by
    simp [leafAddr,show j ≠ 0 by omega,List.getElem?_eq_none (by omega : xs.length ≤ j-1)]
  rw [high i (by omega),←high (n+1) (by omega),marks _ le_rfl]
  have := d.redEnd.isLt
  have := d.beforeBlue.isLt
  simp [ProtectedColoring.inspect,show ¬n+1 ≤ d.redEnd.val by omega,
    show ¬i ≤ d.redEnd.val by omega,show d.beforeBlue.val < i by omega,
    show d.beforeBlue.val < n+1 by omega]

def QueryReply (xs : List FingerTree24Mut.Item) (valid : Word → Prop) (s : Mem) :
    OracleArray.State.Reply d → Prop
  | .split i _ => s.reg 21 = leafAddr xs i
  | .pause next _ => s.reg 21 = .nil ∧ Scan.Linked s.heap valid (s.reg 24) (atState (leafAddr xs) next)

theorem queryRoutine_runs {valid : Word → Prop} {st : OracleArray.State c}
    (oracle : ReadsColor (Scan.Direct s.heap valid) color test cost)
    (linked : Scan.Linked s.heap valid (s.reg 24) (atState (leafAddr xs) st))
    (nil : s.reg 27 = .nil) (hm : c.Shrinks d) (f : OracleArray.Oracle d)
    (marks : ∀ i, test (leafAddr xs i) = f.read i) :
    let q := (st.shrink hm).query f
    ∃ t, (queryRoutine color).Runs s t ((2*cost+34)*(2*q.rounds)+3) s.size ∧
      t.heap = s.heap ∧ t.reg 27 = .nil ∧ t.reg 28 = s.reg 28 ∧ QueryReply xs valid t q.reply := by
  have eq := walk_exact marks (st.shrink hm)
  rw [resume] at eq
  have safe : (walk test (atState (leafAddr xs) st)).1 ≠ .invalid := by
    rw [eq];cases ((st.shrink hm).query f).reply <;> simp [result]
  obtain ⟨u,run,heap,nu,stable,out⟩ := Scan.scanRoutine_runs oracle linked nil safe
  rw [eq] at run out
  let t := u.put 24 (u.reg 26)
  have save : (Assignment.routine (.copy 26 24) 10).Runs u t 1 u.size := Assignment.runs rfl
  refine ⟨t,(Routine.seq_runs 27 run save).mono le_rfl (by simp [Store.size,heap]),
    heap,by simp +decide [t,Store.put,nu],by simp +decide [t,Store.put,stable],?_⟩
  dsimp only at out ⊢
  cases e : ((st.shrink hm).query f).reply <;> rw [e] at out <;>
    simpa +decide [t,Store.put,QueryReply,heap,result,Scan.Result] using out

/-- The mutable tree and the read-only decision rows coexist in one heap.
A pause keeps the linked continuation. A hit identifies an actual stored
key and payload, independent of whether payloads are unique. -/
structure ClosedRep (s : Mem) (xs : List FingerTree24Mut.Item) (valid : Word → Prop)
    (st : OracleArray.State c) (root phi : ℕ) (owned frame : Rows) : Prop where
  tree : Tree24Model root xs phi owned
  heap : s.heap = owned ∪ frame
  disj : owned.Disjoint frame
  length : xs.length = n
  nil : s.reg 27 = .nil
  linked : Scan.Linked s.heap valid (s.reg 24) (atState (leafAddr xs) st)
  history : Replay.ValidHistory st

variable {ι : Type} {links : Links ι ℕ} {L : Layout links} {w : Span L}
    {old new : ProtectedColoring w.size} {prev now : ι → Bool × Bool}
    {valid : Word → Prop} {st : OracleArray.State old} {root phi : ℕ} {owned frame : Rows}

theorem physical_split_runs (a : ClosedRep s xs valid st root phi owned frame)
    (oracle : ReadsColor (Scan.Direct s.heap valid) color test cost)
    (keys : Ranked L) (ports : Ports L) (block : Interval.Closed w old) (hm : old.Shrinks new)
    (before : Local w old prev) (after : Local w new now)
    (f : OracleArray.Oracle new) (marks : ∀ j, test (leafAddr xs j) = f.read j)
    {i : ℕ} {hit : new.Uncolored i} (seen : ((st.shrink hm).query f).reply = .split i hit) :
    ∃ t work leaf fee it row,
      (queryRoutine color).Runs s t work s.size ∧ t.heap = s.heap ∧
      t.reg 27 = .nil ∧ t.reg 28 = s.reg 28 ∧ t.reg 21 = .ptr it.addr ∧ xs[i-1]? = some it ∧
      t.heap.lookup it.addr = some row ∧ row lowField = .scalar it.key ∧ row payloadField = it.payload ∧
      physical ports block hm prev now = (.split leaf,fee) ∧ L.height leaf = 0 ∧
      L.start leaf = w.base+i-1 ∧
      block.position.moves+fee ≤ 1158*SplitterTree.limit w.size i+2321 ∧
      work ≤ (2*cost+34)*(4*SplitterTree.limit w.size i+4)+3 := by
  obtain ⟨t,run,heap,nil,stable,res⟩ := queryRoutine_runs oracle a.linked a.nil hm f marks
  have budget := ((st.shrink hm).query f).account
  rw [seen] at res budget
  obtain ⟨leaf,fee,eq,level,rank,paid⟩ :=
    on_split keys block hm (fun _ => rfl) (fun _ => rfl) a.history f seen
  have hi : i ≤ xs.length := by rw [a.length];exact hit.real.2
  have lt : i-1 < xs.length := by have := hit.real;omega
  obtain ⟨_,tr,_,order,_,_,_,stored,_⟩ := a.tree
  obtain ⟨_,row,lk,_,_,_,_,_,key,_,pay⟩ := tr.item_stored_of_mem_inOrder stored
    xs[i-1] (by rw [order];exact List.getElem_mem lt)
  refine ⟨t,_,leaf,fee,xs[i-1],row,run,heap,nil,stable,?_,List.getElem?_eq_getElem lt,?_,key,pay,
    (physical_eq keys ports block hm before after).trans eq,level,rank,paid,?_⟩
  · exact Eq.trans res (leafAddr_item hit.real.1 hi)
  · rw [heap,a.heap];exact lookup_union_owned lk
  · gcongr;omega

theorem physical_pause_runs (a : ClosedRep s xs valid st root phi owned frame)
    (oracle : ReadsColor (Scan.Direct s.heap valid) color test cost)
    (keys : Ranked L) (ports : Ports L) (block : Interval.Closed w old) (hm : old.Shrinks new)
    (before : Local w old prev) (after : Local w new now)
    (f : OracleArray.Oracle new) (marks : ∀ j, test (leafAddr xs j) = f.read j)
    {next : OracleArray.State new} {cover : ∀ i, ¬new.Uncolored i}
    (seen : ((st.shrink hm).query f).reply = .pause next cover) :
    ∃ t work next' fee,
      (queryRoutine color).Runs s t work s.size ∧ t.heap = s.heap ∧ t.reg 28 = s.reg 28 ∧ t.reg 21 = .nil ∧
      ClosedRep t xs valid next root phi owned frame ∧
      physical ports block hm prev now = (.pause next',fee) ∧ fee+next'.energy ≤ block.energy+1 ∧
      work+(2*cost+34)*(2*st.moves) = (2*cost+34)*(2*(next.moves+1))+3 := by
  obtain ⟨t,run,heap,nil,stable,res⟩ := queryRoutine_runs oracle a.linked a.nil hm f marks
  have budget := ((st.shrink hm).query f).account
  rw [seen] at res budget
  simp only [OracleArray.State.shrink_moves] at budget
  obtain ⟨q,k,eq,fee⟩ := on_pause block hm (w.pad old).inspect (w.pad new).inspect cover
  refine ⟨t,_,q,k,run,heap,stable,res.1,⟨a.tree,heap.trans a.heap,a.disj,a.length,nil,res.2,
    a.history.saved hm f seen⟩,(physical_eq keys ports block hm before after).trans eq,fee,?_⟩
  rw [←budget];ring

end DCH.Unified.Merger.Splitter

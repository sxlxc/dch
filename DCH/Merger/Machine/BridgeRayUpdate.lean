module

public import DCH.Merger.Machine.BridgeRayCachedDispatch
public import DCH.Merger.Machine.FlagGeometry

/-! One ray repair instruction for either source and either endpoint.
Its preconditions are the geometric inputs, source-splice output, and
one slot of the old four-finger directory. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RayScan
open PointerMachine FingerTree.Code SourceSplice Overlay
open scoped Classical

structure Edit where
  owner : Bool
  pivot : Cell
  pre : List Cell
  inserted : List Cell
  post : List Cell
  fixed : List Cell

def Edit.before (e : Edit) (g : Bool) := if g=e.owner then e.pre++e.pivot::e.post else e.fixed
def Edit.after_ (e : Edit) (g : Bool) := if g=e.owner then e.pre++e.inserted++e.post else e.fixed

def atRay (xs : Bool→List Cell) (g left : Bool) := atTip (oriented left (xs g)) left (tipOf (xs (!g)) left)
def slotWord (xs : Bool→List Cell) (g left : Bool) := word (atRay xs g left).head?

structure Edit.Valid (e : Edit) (I : Inputs) (L : List Point) : Prop where
  beforePoints : ∀ g,(e.before g).map Cell.point=UpperChain (I.side g).toFinset
  afterPoints : ∀ g,(e.after_ g).map Cell.point=UpperChain ((I.replace e.owner e.pivot.point L).side g).toFinset
  distinct : ((e.pre++e.pivot::e.post).map Cell.addr).Nodup
  packet : e.inserted.map Cell.point=L

structure Ready (e : Edit) (roots : Bool→ℕ) (dir : ℕ) (s : Mem) : Prop where
  source : ∀ g,Thread s.heap (roots g) (e.after_ g)
  headers : ∀ g,s.reg (header g)=.ptr (roots g)
  directory : s.reg 38=.ptr dir
  nil_ : s.reg 5=.nil
  zero : s.reg 19=.scalar 0
  pivot : s.reg 6=.ptr e.pivot.addr
  pred : s.reg 3=word e.pre.getLast?
  succ : s.reg 4=word e.post.head?

def fixRay (d g left : Bool) := if g=d then spliceFinger g left else moving g left
def fixCost (g left : Bool) (n : ℕ) := spliceCost g left+2*unit left*n
def storedCredit (I : Inputs) (g left : Bool) := (credits I g left).card*unit left

theorem update_one (e : Edit) {I : Inputs} {L : List Point} (valid : e.Valid I L)
    (legal : LegalReplace I e.owner e.pivot.point L) (gp : GeneralPosition (I.replace e.owner e.pivot.point L).points)
    (ex : exclusive (I.replace e.owner e.pivot.point L))
    (g left : Bool) (s : Mem) (roots : Bool→ℕ) (dir : ℕ) (ready : Ready e roots dir s)
    (cache : read s.heap dir (fingerField g left)=some (slotWord e.before g left)) :
    let J := I.replace e.owner e.pivot.point L
    ∃ t k,(fixRay e.owner g left).Runs s t k s.size ∧
      k+storedCredit J g left≤fixCost g left L.length+storedCredit I g left ∧
      t.heap=setField s.heap dir (fingerField g left) (slotWord e.after_ g left) ∧
      positioned t (atRay e.after_ g left) ∧ t.reg 36=word (tipOf (e.after_ (!g)) left) ∧
      ∀ i,repairSafe i → t.reg i=s.reg i := by
  let J := I.replace e.owner e.pivot.point L
  by_cases same : g=e.owner
  · have not_ : (!g)≠e.owner := by rw [←same];cases g <;> decide
    have before := valid.beforePoints g
    have after_ := valid.afterPoints g
    have oldRoof : e.before g=e.pre++e.pivot::e.post := by simp [Edit.before,same]
    have newRoof : e.after_ g=e.pre++e.inserted++e.post := by simp [Edit.after_,same]
    have sameTip : e.before (!g)=e.after_ (!g) := by simp [Edit.before,Edit.after_,not_]
    have aside (q : Cell) (m : q∈e.pre++e.post) : q.addr≠e.pivot.addr := by
      have nd := valid.distinct
      rw [List.map_append,List.map_cons,List.nodup_append] at nd
      rcases List.mem_append.mp m with h|h
      · exact fun eq => nd.2.2 _ (List.mem_map_of_mem (f:=Cell.addr) h) _ List.mem_cons_self eq
      · exact fun eq => (List.nodup_cons.mp nd.2.1).1 (eq ▸ List.mem_map_of_mem (f:=Cell.addr) h)
    have pri : s.reg (predReg left)=word (orientedPre left e.pre e.post).getLast? := by
      cases left;simpa [predReg,orientedPre] using ready.succ;exact ready.pred
    have held : read s.heap dir (fingerField g left)=some (word (atTip (oriented left (e.pre++e.pivot::e.post)) left (tipOf (e.after_ (!g)) left)).head?) := by
      simpa only [slotWord,atRay,oldRoof,sameTip] using cache
    obtain ⟨t,run,heap,where_,end_,_,frame_⟩ := splice_finger_run g left s e.pre e.post e.inserted e.pivot
      (e.after_ (!g)) (roots g) (roots (!g)) dir (newRoof ▸ ready.source g) (ready.source _) (oldRoof ▸ oriented_sort before left)
      (newRoof ▸ oriented_sort after_ left) aside (ready.headers _) (ready.headers _) ready.directory ready.nil_ ready.zero ready.pivot pri held
    have len : e.inserted.length=L.length := by simpa only [List.length_map] using congrArg List.length valid.packet
    have pay := settle legal g left ∅ (Finset.empty_subset _)
    have allowance : (credits J g left).card≤(credits I g left).card+L.length := by simpa only [Finset.card_empty,Nat.zero_add,ite_eq_left same] using pay
    have bill := Nat.mul_le_mul_right (unit left) allowance
    rw [Nat.add_mul,Nat.mul_comm L.length] at bill
    refine ⟨t,_,by simpa only [fixRay,ite_eq_left same] using run,?_,?_,?_,end_,frame_⟩
    · dsimp only [storedCredit,fixCost];rw [len,Nat.mul_assoc,show 2*(unit left*L.length)=unit left*L.length+unit left*L.length by omega]
      dsimp only [J] at bill;omega
    · simpa only [slotWord,atRay,newRoof] using heap
    · simpa only [atRay,newRoof] using where_
  · have edited : (!g)=e.owner := by cases g <;> cases h : e.owner <;> simp_all
    have non : e.before (!g)≠[] := by simp [Edit.before,edited]
    obtain ⟨c,src⟩ : ∃ c,tipOf (e.before (!g)) left=some c := by
      cases left;exact ⟨_,List.getLast?_eq_some_getLast non⟩;exact ⟨_,List.head?_eq_some_head non⟩
    have end_ : endpoint (UpperChain (I.side (!g)).toFinset) left=some c.point := by rw [←tip_point (valid.beforePoints _) left,src];rfl
    have roof : e.before g=e.after_ g := by simp [Edit.before,Edit.after_,same]
    have cur : read s.heap dir (fingerField g left)=some (word (frontier left (axis left c.point) (oriented left (e.after_ g))).head?) := by
      simpa [slotWord,atRay,atTip,src,roof] using cache
    obtain ⟨t,k,run,pay,heap,where_,end_,_,frame_⟩ := moving_run legal g left same c.point end_ s e.after_ roots ready.source valid.afterPoints gp ex
      (ready.headers _) dir ready.directory cur ready.nil_ ready.zero
    exact ⟨t,k,by simpa only [fixRay,ite_eq_right same] using run,by dsimp only [storedCredit,fixCost,spliceCost];omega,heap,where_,end_,frame_⟩

theorem Ready.after_write {e : Edit} {roots dir s t} (input : Ready e roots dir s) {g left w}
    (live : dir∈s.heap.keys) (heap : t.heap=setField s.heap dir (fingerField g left) w)
    (frame_ : ∀ i,repairSafe i → t.reg i=s.reg i) : Ready e roots dir t := by
  refine ⟨fun i => VisibleFlags.Thread.copy (input.source i) ?_,fun i => (frame_ _ (by unfold repairSafe fingerSafe;cases i <;> decide)).trans (input.headers i),
    (frame_ _ (by unfold repairSafe fingerSafe;decide)).trans input.directory,(frame_ _ (by unfold repairSafe fingerSafe;decide)).trans input.nil_,
    (frame_ _ (by unfold repairSafe fingerSafe;decide)).trans input.zero,(frame_ _ (by unfold repairSafe fingerSafe;decide)).trans input.pivot,
    (frame_ _ (by unfold repairSafe fingerSafe;decide)).trans input.pred,(frame_ _ (by unfold repairSafe fingerSafe;decide)).trans input.succ⟩
  intro a f safe
  rw [heap,set_read live]
  have ne : f≠fingerField g left := by rcases safe with rfl|rfl|rfl <;> cases g <;> cases left <;> decide
  simp [ne]

end DCH.Merger.Physical.BridgeCode.RayScan

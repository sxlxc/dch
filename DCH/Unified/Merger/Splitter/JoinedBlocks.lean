module
public import DCH.Unified.Merger.Splitter.JoinedPrepend
public import DCH.Unified.Merger.Splitter.FullPair
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.Splitter.Full
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut ClosedTree
open CertRefine hiding Program
open FingerTree24SplitJoin (Rep C_pot_join C_split)
open scoped Classical

/-- The right root and both fingers stay live across each boundary test. -/
structure Blocks (s : Mem) (xs ys zs : List Item) (p q : ℕ) (a g b f : Rows) : Prop where
  left : OpenTreeRep s xs p a g
  side : Side s.reg zs q b
  count : s.reg 10 = num zs.length
  dis : b.Disjoint f
  packet : Packet (b ∪ f) ys g
  cursor : s.reg 31 = firstPtr ys
  last : s.reg 30 = firstPtr zs

variable {s t : Mem} {xs ys zs : List Item} {p q : ℕ} {a g b f : Rows}

theorem Blocks.stage (u : Blocks s xs ys zs p q a g b f) :
    ∃ right, StageRep s right xs ys zs p q a g b f := by
  let r : Mem := ⟨(fun i => if i = 0 then s.reg 7 else if i = 24 then s.reg 8 else
    if i = 25 then s.reg 9 else if i = 26 then s.reg 10 else s.reg i),b ∪ f⟩
  refine ⟨r,u.left,⟨?_,rfl,u.dis,?_,?_,?_,?_,?_⟩,u.packet,u.cursor,u.last⟩
  all_goals simp +decide [r,u.side.shape,u.side.left,u.side.right,u.count,num,u.left.null,u.left.unit]

theorem Blocks.keep (u : Blocks s xs ys zs p q a g b f) (k : Preserved s t) :
    Blocks t xs ys zs p q a g b f :=
  ⟨k.rep u.left,⟨by rw [k.reg 7 (by decide)];exact u.side.shape,
    (k.reg 8 (by decide)).trans u.side.left,(k.reg 9 (by decide)).trans u.side.right⟩,
    (k.reg 10 (by decide)).trans u.count,u.dis,u.packet,(k.reg 31 (by decide)).trans u.cursor,
    (k.reg 30 (by decide)).trans u.last⟩

def length3 (xs ys zs : List Item) := xs.length+ys.length+zs.length

theorem Blocks.size (u : Blocks s xs ys zs p q a g b f) :
    s.size ≤ f.keys.card + 2*length3 xs ys zs := by
  have sz := u.left.size_le
  rw [u.packet.card,rows_union_card u.dis] at sz
  have := u.side.card
  unfold length3;omega

theorem Blocks.whole (u : Blocks s xs ys zs p q a g b f) :
    Packet (a ∪ (b ∪ f)) ys s.heap ∧ a.Disjoint (b ∪ f) := by
  rw [u.left.heap]
  exact ⟨framePacket u.packet u.left.disj,fun i m n => u.left.disj i m (below u.packet n)⟩

theorem Blocks.turn (u : Blocks s xs ys zs p q a g b f) (k : Flipped s t) :
    ∃ h, OpenTreeRep t zs q b h ∧ Packet (a ∪ f) ys h ∧ Side t.reg xs p a ∧
      a.Disjoint f ∧ t.reg 10 = num xs.length ∧ t.reg 31 = firstPtr ys := by
  obtain ⟨pkt,d⟩ := u.whole
  obtain ⟨ab,af⟩ := (Finmap.disjoint_union_right ..).mp d
  rw [←Finmap.union_assoc,Finmap.union_comm_of_disjoint ab,Finmap.union_assoc] at pkt
  obtain ⟨h,pkt',dis,eq⟩ := peel pkt ((Finmap.disjoint_union_right ..).mpr
    ⟨Finmap.Disjoint.symm _ _ ab,u.dis⟩)
  exact ⟨h,⟨by rw [k.root];exact u.side.shape,k.heap.trans eq,dis,k.left.trans u.side.left,
    k.right.trans u.side.right,k.count.trans u.count,(k.keep 27 (by decide)).trans u.left.null,
    (k.keep 28 (by decide)).trans u.left.unit⟩,pkt',
    ⟨by rw [k.back];exact u.left.shape,k.first.trans u.left.left,k.last.trans u.left.right⟩,
    af,k.len.trans u.left.count,(k.keep 31 (by decide)).trans u.cursor⟩

def movePorts : List (Fin 32) := [4,5,7,8,9,10,29]
def moveCode := protect transferCell movePorts
def moveFee := packetFee + K_del*(extendCost+10) + 100

theorem move_runs {i : Item} (u : Blocks s xs (i::ys) zs p q a g b f)
    (ord : ∀ x ∈ xs, x.key < i.key) :
    ∃ t j p' a' g' w, Run moveCode s t w (f.keys.card+2*length3 xs (i::ys) zs+1) ∧
      Blocks t (xs ++ [⟨j,i.key,i.payload⟩]) ys zs p' q a' g' b f ∧
      t.reg 4 = s.reg 4 ∧ t.reg 5 = s.reg 5 ∧ t.reg 29 = s.reg 29 ∧
      w+scale*p' ≤ scale*p+K_del*(extendCost+10)+28 := by
  obtain ⟨v,j,p',a',g',w,run,op,pkt,cur,last,fee⟩ :=
    transferCell_runs u.left u.packet u.cursor ord
  rw [Nat.add_assoc (C_pot_ins*p)] at fee
  have cost := scaled fee
  have := u.side.card
  refine ⟨_,j,p',a',g',_,(protect_runs movePorts (by decide) run).mono le_rfl ?_,
    ⟨⟨?_,op.heap,op.disj,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_⟩,?_,u.dis,pkt,?_,?_⟩,?_,?_,?_,?_⟩
  · rw [rows_union_card u.dis,length3,List.length_cons];omega
  all_goals first
    | solve | simp +decide [overlay,movePorts,op.shape,op.left,op.right,op.count,op.null,op.unit,
        u.side.shape,u.side.left,u.side.right,u.count,cur,last,u.last]
    | rw [show movePorts.length = 7 from rfl];omega

end DCH.Unified.Merger.Splitter.Full

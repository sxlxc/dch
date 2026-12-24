module

public import DCH.Parametric.ChunkPatch
public import DCH.Parametric.CarryReport

/-! A newly joined primary returns its convex chain in ascending order.
Bulk packing and bulk loading produce the named chunk catalog in
linear time. An old block streams its named chunks in the same order. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic ChainTree IntervalTree Cslib.Algorithms.Lean
open scoped Classical

def build (base h : ℕ) (chain : List Point) : TimeM ℕ Patch :=
  let packed := packList h chain
  let born := pieces base packed
  let tree := finishRoots (h := 0) born
  ⟨⟨tree.val.1,[],born,none,none,base+born.length⟩,
    Chunks.streamCost h Chunks.empty chain + tree.val.2 + 3*chain.length+3*born.length+3⟩

theorem build_ok (base h : ℕ) (S : Finset Point) (pos : 0 < h) (chain : List Point) (eq : chain = UpperChain S) :
    let z := build base h chain
    Represents z.ret.tree S h ∧ sequence z.ret.tree = z.ret.born ∧
      z.ret.born.map Piece.name = List.range' base z.ret.born.length ∧ z.ret.next = base+z.ret.born.length ∧
      z.ret.born.length*h ≤ chain.length+h ∧ z.time ≤ 22*chain.length+5 := by
  let packed := packList h chain
  let born := pieces base packed
  obtain ⟨flat,valid⟩ := packList_spec h pos chain
  obtain ⟨data,names⟩ := pieces_spec base packed (fun b m => List.ne_nil_of_length_pos (valid b m).1)
  have len : born.length = packed.length := by simpa using congrArg List.length data
  have tree := (finishRoots (h := 0) born).property
  have present : contents (h := 0) born = born := by simp [contents,level]
  have built := tree.1.trans present
  have repr : Represents (finishRoots (h := 0) born).val.1 S h := by
    unfold Represents content; rw [built,show born.map Piece.points = packed from data]
    exact ⟨flat.trans eq,valid⟩
  have count := (pack_count h pos chain)
  have small := packs_count h pos chain
  have linear := (Chunks.pack h pos chain).2.2.2
  change packed.length ≤ _ at small
  have bound : born.length ≤ chain.length := len ▸ small
  refine ⟨repr,built,?_,rfl,?_,?_⟩
  · change born.map Piece.name = List.range' base born.length
    rwa [len]
  · change born.length*h ≤ _
    rwa [len]
  · change Chunks.streamCost h Chunks.empty chain+(finishRoots (h := 0) born).val.2+3*chain.length+3*born.length+3 ≤ _
    have work : (finishRoots (h := 0) born).val.2 ≤ 8*chain.length+1 := tree.2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ bound) _)
    have charge := Nat.mul_le_mul_left 3 bound
    linarith only [linear,work,charge]

def emitSeq {α} : {h : ℕ} → ChainTree.Tree α h → List α → List α
  | 0, a, acc => a::acc
  | _+1,t,acc =>
    match t.children with
    | .two a b => emitSeq a (emitSeq b acc)
    | .three a b c => emitSeq a (emitSeq b (emitSeq c acc))

theorem emitSeq_eq {α} : ∀ {h} (t : ChainTree.Tree α h) (acc : List α), emitSeq t acc = items t ++ acc := by
  intro h; induction h with
  | zero => intro a acc; rfl
  | succ h ih =>
    rintro ⟨c,_,_,rfl,rfl⟩ acc; cases c <;> simp [emitSeq,items,level,parent,Children.list,ih,List.append_assoc]

def listAll (s : Tree) : TimeM ℕ (List Piece) :=
  match s with
  | none => ⟨[],1⟩
  | some t => ⟨emitSeq t.tree [],3*records t.tree+1⟩

theorem listAll_ok (s : Tree) : (listAll s).ret = sequence s ∧ (listAll s).time ≤ 6*(sequence s).length+1 := by
  cases s with
  | none => exact ⟨rfl,le_rfl⟩
  | some t =>
    have := (size_bounds t.tree).2
    exact ⟨by simp [listAll,ChainTree.sequence,emitSeq_eq],by change 3*records t.tree+1 ≤ 6*(items t.tree).length+1; omega⟩

theorem count_le_points (cs : List Piece) : cs.length ≤ (cs.flatMap Piece.points).length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simpa [Piece.points] using Nat.succ_le_succ ((Nat.le_add_left _ c.rest.length).trans' ih)

theorem catalog_fit {σ rep h} {s : Tree} {b : Block (σ := σ) rep} (ok : Represents s b.lines h) :
    (sequence s).length ≤ b.weight := by
  have points : (sequence s).flatMap Piece.points = UpperChain b.lines := ok.1
  have n := count_le_points (sequence s)
  rw [points] at n
  have nd := (upperChain_increasing b.lines).imp (fun lt e => lt.ne (congrArg Prod.fst e))
  have bound : (UpperChain b.lines).length ≤ b.lines.card := by
    rw [←List.toFinset_card_of_nodup nd]
    exact Finset.card_le_card (fun p m => upperVertices_subset _ (mem_upperChain.mp (List.mem_toFinset.mp m)))
  exact n.trans (bound.trans b.fit)

end DCH.Parametric.Outer.Catalog

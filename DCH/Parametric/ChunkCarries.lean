module

public import DCH.Parametric.ChunkBirth
public import DCH.Parametric.PhysicalCarry

/-! Follow the physical rank carry with chunk retirements and births.
Every incoming catalog is read from its original rank slot, including the
singleton or the intermediate output of the preceding promotion. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic ChainTree Tournament BlockState IntervalTree Cslib.Algorithms.Lean

structure Promotion where
  rank : ℕ
  old : List (List Piece)
  issued : Patch

def collect : List Tree → TimeM ℕ (List (List Piece))
  | [] => ⟨[],1⟩
  | s::rest =>
    let one := listAll s
    let tail := collect rest
    ⟨one.ret::tail.ret,one.time+tail.time+1⟩

theorem collect_ok (ts : List Tree) :
    (collect ts).ret=ts.map ChainTree.sequence ∧ (collect ts).time ≤
      6*(ts.map (fun t => (sequence t).length)).sum + 2*ts.length+1 := by
  induction ts with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons s ts ih =>
    have z := listAll_ok s
    exact ⟨congrArg₂ List.cons z.1 ih.1,by change (listAll s).time+(collect ts).time+1 ≤ _; simp; omega⟩

structure Published where
  tree : Tree
  next : ℕ
  changes : List Promotion
  time : ℕ

def publish {σ rep depth} (h : ℕ) (c : Cache Tree depth) (base : ℕ) (seed : Tree) :
    Buckets (Route depth) → List (Birth (σ := σ) rep) → Published
  | q::qs,b::rest =>
    let src := seed::q.map c.get
    let gone := collect src
    let made := build base h b.chain
    let tail := publish h c made.ret.next made.ret.tree qs rest
    ⟨tail.tree,tail.next,⟨b.rank,gone.ret,made.ret⟩::tail.changes,
      gone.time+made.time+tail.time+(depth+2)*q.length+3⟩
  | _,_ => ⟨seed,base,[],1⟩

def Matched {σ rep} (h : ℕ) (z : Promotion) (b : Birth (σ := σ) rep) :=
  z.rank=b.rank ∧ z.old.map (fun cl => cl.flatMap Piece.points) = b.retired ∧
    Represents z.issued.tree b.output.lines h ∧ z.issued.born=sequence z.issued.tree ∧
    z.issued.born.map Piece.name=List.range' (z.issued.next-z.issued.born.length) z.issued.born.length

theorem publish_ok {σ ops rep φ C dep} (hs : Merger.Spec (σ := σ) ops rep φ C) (g level h : ℕ) (pos : 0<h)
    (c : Cache Tree dep) (k : Cache (Block rep) dep) (base : ℕ) (seed : Tree) (x : Block rep)
    (bs : Buckets (Route dep)) (rx : Represents seed x.lines h)
    (correct : ∀ i ∈ bs.flatten, Represents (c.get i) (k.get i).lines h)
    (positive : 1 ≤ x.weight) (allPos : ∀ i ∈ bs.flatten, 1 ≤ (k.get i).weight)
    (apart : Apart (primary hs) (x::(rankData k.get bs).flatten)) :
    let P := primary hs
    let data := rankData k.get bs
    let steps := (journal hs g level x data).steps
    let z := publish h c base seed bs steps
    let dest := (carry P g x data).entry
    z.changes.Forall₂ (Matched h) steps ∧ Represents z.tree dest.lines h ∧
      z.time+40*x.weight ≤ 1+40*pushMass g P.weight (fun ks => (group P ks).ret) x data +
        (dep+2)*(plan g bs).retired.length := by
  let P := primary hs
  induction bs generalizing level base seed x with
  | nil => simp [journal,carry,rankData,publish,plan,pushMass,rx,primary]
  | cons q qs ih =>
    by_cases stop : q.length+1<g
    · simp [journal,carry,rankData,publish,plan,pushMass,stop,rx,primary]
    · let src := x::q.map k.get
      let next := (group P src).ret
      let trees := seed::q.map c.get
      let old := collect trees
      let stacked := streams src
      let chain := envelopeStream next
      let made := build base h chain.ret
      let created : Birth rep := ⟨level+1,src,stacked.ret,next,chain.ret⟩
      have sep : Apart P (src++(rankData k.get qs).flatten) := apart
      have wt : next.weight = massOf Store.weight src := group_weight P src
      have highest (i) (m : i ∈ q) : i ∈ (q::qs).flatten := by simp [m]
      have bound : 1 ≤ next.weight := by
        change next.weight = x.weight + _ at wt; omega
      have shape : trees.map (fun t => (sequence t).flatMap Piece.points) = stacked.ret := by
        rw [(streams_ok src).1]
        change (sequence seed).flatMap Piece.points :: _ = UpperChain x.lines::_
        rw [show (sequence seed).flatMap Piece.points=UpperChain x.lines from rx.1,List.map_map,List.map_map]
        exact congrArg (List.cons _) (List.map_congr_left (fun i mi => (correct i (highest _ mi)).1))
      have written := build_ok base h next.lines pos chain.ret (envelope_ok next).1
      obtain ⟨paired,nextRep,paid⟩ := ih (level+1) made.ret.next made.ret.tree next written.1
        (fun i mi => correct i (by simp [mi])) bound (fun i mi => allPos i (by simp [mi]))
        (union_separate P src _ sep)
      have same : Matched h ⟨level+1,old.ret,made.ret⟩ created := by
        refine ⟨rfl,?_,written.1,written.2.1.symm,?_⟩
        · change (collect trees).ret.map _ = stacked.ret
          rw [(collect_ok trees).1,List.map_map]; exact shape
        · change made.ret.born.map Piece.name = _
          have eq : made.ret.next-made.ret.born.length=base := by
            have := written.2.2.2.1; change made.ret.next=base+made.ret.born.length at this; omega
          rw [eq]; exact written.2.2.1
      have lengths : (trees.map (fun t => (sequence t).length)).sum ≤ next.weight := by
        rw [wt]; change (sequence seed).length+_ ≤ x.weight+_
        apply Nat.add_le_add (catalog_fit rx)
        simp only [List.map_map]
        exact List.sum_le_sum (l := q) (fun i mi => catalog_fit (correct i (highest _ mi)))
      have number : trees.length ≤ next.weight := by
        rw [wt]; change (q.map c.get).length+1 ≤ x.weight + ((q.map k.get).map Store.weight).sum
        simp only [List.length_map,List.map_map,Function.comp_def]
        have := List.sum_le_sum (l := q) (f := fun _ => 1) (g := fun i => (k.get i).weight)
          (fun i mi => allPos _ (highest _ mi))
        simp only [List.map_const',List.sum_replicate_nat,Nat.mul_one] at this; omega
      have vc : chain.ret.length ≤ next.weight := by
        rw [(envelope_ok next).1]
        have nd := (upperChain_increasing next.lines).imp (fun lt e => lt.ne (congrArg Prod.fst e))
        rw [←List.toFinset_card_of_nodup nd]
        exact (Finset.card_le_card (fun _ m => upperVertices_subset _ (mem_upperChain.mp (List.mem_toFinset.mp m)))).trans next.fit
      have frame := (collect_ok trees).2
      have bulk := written.2.2.2.2.2
      simp only [rankData,journal,plan,carry,List.map_cons,List.length_cons,List.length_map,stop,ite_false,publish,pushMass]
      refine ⟨.cons same paired,nextRep,?_⟩
      let tail := publish h c made.ret.next made.ret.tree qs (journal hs g (level+1) next (rankData k.get qs)).steps
      change tail.time+40*next.weight ≤ 1+40*pushMass g P.weight (fun ks => (group P ks).ret) next (rankData k.get qs)+_ at paid
      change old.time+made.time+tail.time+(dep+2)*q.length+3+40*x.weight ≤
        1+40*(x.weight+pushMass g P.weight (fun ks => (group P ks).ret) next (rankData k.get qs))+(dep+2)*(q++(plan g qs).retired).length
      simp only [List.length_append,Nat.mul_add]
      change old.time ≤ _ at frame; change made.time ≤ _ at bulk
      omega

end DCH.Parametric.Outer.Catalog

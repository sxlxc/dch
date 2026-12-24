module

public import DCH.Parametric.ReachableSpace

/-! Every emitted line entry belongs to a newly born chunk or to a
chunk retired by the same physical transaction. The reserve is the
actual number of visible entries in all occupied primary chunk stores. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic Tournament ChainTree IntervalTree IntervalTree.Maintenance Cslib.Algorithms.Lean
open scoped Classical

def lineCount (ps : List Piece) := (ps.flatMap Piece.points).length
def treeLoad (trees : List Tree) := (trees.map (fun t => lineCount (sequence t))).sum
def flow (ps : List Promotion) := (ps.map (fun p => (p.old.map lineCount).sum+lineCount p.issued.born)).sum

theorem build_sequence (base h : ℕ) (xs : List Point) :
    sequence (build base h xs).ret.tree=(build base h xs).ret.born := by
  let born := (build base h xs).ret.born
  have tree := (finishRoots (h:=0) born).property.1
  exact tree.trans (by simp [contents,level,born])

theorem packed_lines (h : ℕ) (ps : List Piece) (bounded : ∀ p ∈ ps, p.points.length<2*h) :
    lineCount ps ≤ 2*h*ps.length := by
  induction ps with
  | nil => simp [lineCount]
  | cons p ps ih =>
    have step := ih (fun r m => bounded r (List.mem_cons_of_mem _ m))
    have size := bounded p List.mem_cons_self
    change (p.points++ps.flatMap Piece.points).length ≤ _
    rw [List.length_append,List.length_cons,Nat.mul_succ]; change (ps.flatMap Piece.points).length≤_ at step; omega

theorem packed_build (h base : ℕ) (pos : 0<h) (xs : List Point) :
    let ps := (build base h xs).ret.born
    lineCount ps≤2*h*ps.length := by
  obtain ⟨_,fit⟩ := packList_spec h pos xs
  obtain ⟨piecesEq,_⟩ := pieces_spec base (packList h xs) (fun c m => List.ne_nil_of_length_pos (fit c m).1)
  apply packed_lines
  intro p m; exact (fit p.points (piecesEq ▸ List.mem_map_of_mem m)).2.1

theorem cascade_volume {σ ops rep φ C dep} (hs : Merger.Spec (σ := σ) ops rep φ C) (g level h : ℕ) (pos : 0<h)
    (c : Cache Tree dep) (k : Cache (Block rep) dep) (base : ℕ) (seed : Tree) (x : Block rep) (bs : Buckets (Route dep)) :
    let data := rankData k.get bs
    let z := publish h c base seed bs (journal hs g level x data).steps
    let q := plan g bs
    flow z.changes+treeLoad (z.tree::(q.first++q.tail.flatten).map c.get) ≤
      treeLoad (seed::bs.flatten.map c.get)+4*h*issued z.changes := by
  induction bs generalizing base seed x level with
  | nil => simp [publish,treeLoad,flow,plan,issued]
  | cons b bs ih =>
    by_cases stop : b.length+1<g
    · simp [rankData,journal,publish,treeLoad,flow,plan,issued,stop]
    · let next := (group (BlockState.primary hs) (x::b.map k.get)).ret
      let made := (build base h (envelopeStream next).ret).ret
      let src := seed::b.map c.get
      let tail := publish h c made.next made.tree bs (journal hs g (level+1) next (rankData k.get bs)).steps
      let q := plan g bs
      have bound := ih (level+1) made.next made.tree next
      change flow tail.changes+treeLoad (tail.tree::(q.first++q.tail.flatten).map c.get) ≤ treeLoad (made.tree::bs.flatten.map c.get)+4*h*issued tail.changes at bound
      have fresh : lineCount made.born≤2*h*made.born.length := packed_build h base pos _
      have pre : ((collect src).ret.map lineCount).sum=treeLoad src := by rw [(collect_ok _).1]; simp only [treeLoad,List.map_map,Function.comp_def]
      have madeEq : sequence made.tree=made.born := build_sequence ..
      simp only [rankData,journal,publish,List.map_cons,List.length_map,plan,stop,ite_false]
      change ((collect src).ret.map lineCount).sum+lineCount made.born+flow tail.changes+
        treeLoad (tail.tree::(q.first++q.tail.flatten).map c.get) ≤ treeLoad (seed::(b++bs.flatten).map c.get)+4*h*(made.born.length+issued tail.changes)
      rw [pre]
      have release : treeLoad (seed::(b++bs.flatten).map c.get)=treeLoad src+treeLoad (bs.flatten.map c.get) := by
        simp [src,treeLoad,Nat.add_assoc]
      rw [release,Nat.mul_add]
      change flow tail.changes+_ ≤ lineCount (sequence made.tree)+treeLoad (bs.flatten.map c.get)+_ at bound
      rw [madeEq] at bound
      nlinarith only [bound,fresh]

def Frame.load {σ ops rep φ C H D j} {hs : Merger.Spec (σ := σ) ops rep φ C} {A : Instance H D} (s : Frame hs A j) :=
  treeLoad (s.epoch.head.ranks.flatten.map s.chunks.get)

def Added.volume {σ rep h} (z : Added (σ:=σ) rep h) := lineCount z.singleton.born+flow z.joins
def Removed.volume {σ rep h} (z : Removed (σ:=σ) rep h) := (z.patch.map (fun a => lineCount a.retired+lineCount a.born)).getD 0

theorem add_volume {σ ops rep φ C H D j} {hs : Merger.Spec (σ := σ) ops rep φ C} {A : Instance H D}
    (s : Frame hs A j) (p : Point) (big : 256≤j) (room : s.epoch.count+1≤2^(j+1)) (fresh : p ∉ s.epoch.lines) :
    let z := s.add p big room fresh
    z.data.volume+z.after.load ≤ s.load+4*rankBudget j*z.data.issues := by
  let h := rankBudget j
  let g := degree j
  let x := ((BlockState.primary hs).singleton p).ret
  let q := plan g s.epoch.head.ranks
  let one := (build s.fresh h [p]).ret
  let z := s.add p big room fresh
  let data := rankData s.epoch.head.blocks.get s.epoch.head.ranks
  let pub := publish h s.chunks one.next one.tree s.epoch.head.ranks (journal hs g 0 x data).steps
  have pos : 0<h := Nat.add_pos_left (by decide) _
  obtain ⟨raw,_,singleton,changes,_⟩ := add_origin hs s.store g h p z.data z.returned
  have js := birth_origin hs s.epoch.head g p z.data.primary raw
  have layout := add_layout hs s.store g h p z.data z.returned s.epoch.valid.1.distinct
  change z.data.store.head.ranks.flatten.map z.data.store.chunks.get = (publish h s.chunks one.next one.tree s.epoch.head.ranks z.data.primary.births).tree::(q.first++q.tail.flatten).map s.chunks.get at layout
  rw [js] at layout
  have chain : z.data.joins=pub.changes := by change z.data.joins=(publish h s.chunks one.next one.tree s.epoch.head.ranks _).changes; rw [←js]; exact changes
  have after_ : z.after.load=treeLoad (pub.tree::(q.first++q.tail.flatten).map s.chunks.get) := by
    change treeLoad (z.after.store.head.ranks.flatten.map z.after.store.chunks.get)=_; rw [←z.updated,layout]
  have growth := cascade_volume hs g 0 h pos s.chunks s.epoch.head.blocks one.next one.tree x s.epoch.head.ranks
  have bulk : lineCount one.born ≤ 2*h*one.born.length := packed_build h s.fresh pos [p]
  change flow pub.changes+treeLoad (pub.tree::(q.first++q.tail.flatten).map s.chunks.get) ≤ lineCount (sequence one.tree)+s.load+4*h*issued pub.changes at growth
  rw [show sequence one.tree=one.born from build_sequence ..] at growth
  change (lineCount z.data.singleton.born+flow z.data.joins)+z.after.load ≤ s.load+4*h*(z.data.singleton.born.length+issued z.data.joins)
  rw [after_,show z.data.singleton=one from singleton,chain,Nat.mul_add]
  nlinarith only [growth,bulk]

end DCH.Parametric.Outer.Catalog

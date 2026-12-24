module

public import DCH.Kinetic.MergerPrimary
public import DCH.IntervalTree.Reports
public import DCH.IntervalTree.ChunkLifetime

/-! Streams for the outer logarithmic method. A completed primary block
enumerates its actual indexed upper chain in linear work. Deletion
returns the local ordered output of its checked merger traversal. -/

@[expose] public section
noncomputable section

namespace DCH.Parametric.Outer

open Kinetic Kinetic.ChainTree JoinDelete Merger Cslib.Algorithms.Lean

/-- The index is descending. Accumulating on the left reverses it in a
single traversal with one list cell per output and constant work per node. -/
def emit {α β} (f : α → β) : {h : ℕ} → ChainTree.Tree α h → List β → List β
  | 0, a, acc => f a::acc
  | _+1, t, acc =>
    match t.children with
    | .two a b => emit f b (emit f a acc)
    | .three a b c => emit f c (emit f b (emit f a acc))

theorem emit_eq {α β} (f : α → β) : ∀ {h} (t : ChainTree.Tree α h) (acc : List β),
    emit f t acc = ((items t).map f).reverse ++ acc := by
  intro h
  induction h with
  | zero => intro t acc; rfl
  | succ h ih =>
    rintro ⟨c,_,_,rfl,rfl⟩ acc
    cases c <;> simp [emit,ih,items,level,parent,Children.list,List.reverse_append,List.append_assoc]

def envelopeStream {σ rep} (s : BlockState.Store (σ := σ) rep) : TimeM ℕ (List Point) :=
  match s.block.bind BlockState.Core.index with
  | none => ⟨[],1⟩
  | some t => ⟨emit Neighbors.point t.tree [],3*records t.tree+1⟩

theorem envelope_ok {σ rep} (s : BlockState.Store (σ := σ) rep) :
    (envelopeStream s).ret = UpperChain s.lines ∧ (envelopeStream s).time ≤ 6*s.weight+1 := by
  cases eq : s.block with
  | none =>
    have empty : UpperChain ∅ = [] := List.eq_nil_iff_forall_not_mem.mpr
      (fun _ hm => Finset.notMem_empty _ (upperVertices_subset _ (mem_upperChain.mp hm)))
    simp [envelopeStream,BlockState.Store.lines,eq,empty]
  | some b =>
    have cap := b.fit.trans (s.cap b (by simp [eq]))
    have size := index_space b.indexed
    have rep := b.indexed
    change sequence b.index = chainRecords b.lines at rep
    change indexSpace b.index ≤ 2*b.lines.card at size
    have pointEq := congrArg (fun xs => (xs.map Neighbors.point).reverse) rep
    rw [record_points,List.reverse_reverse] at pointEq
    cases ix : b.index with
    | none =>
      simp [envelopeStream,BlockState.Store.lines,eq,ix]
      simpa [ix,ChainTree.sequence] using pointEq
    | some t =>
      simp only [ix,indexSpace,Option.elim_some] at size
      refine ⟨?_,?_⟩
      · simpa [envelopeStream,eq,ix,emit_eq,BlockState.Store.lines,ChainTree.sequence] using pointEq
      · simp [envelopeStream,eq,ix]; omega

structure Erasure {σ rep} (s : BlockState.Store (σ := σ) rep) where
  block : BlockState.Store rep
  hit : Bool
  exposed : List Point
  time : ℕ

/-- The existential witness names a successful run of the supplied merger.
Its hit bit and exposed points are returned by that same run. -/
theorem erasure_report {σ ops rep φ C} (hs : Spec (σ := σ) ops rep φ C) (s : BlockState.Store rep) (p : Point)
    (mem : p ∈ s.lines) :
    ∃ hit exposed, (hit = true ↔ p ∈ UpperChain s.lines) ∧
      exposed = newlyVisible s.lines (s.lines.erase p) ∧
      ∃ a ∈ s.block, ∃ b ∈ ((BlockState.primary hs).erase s p).ret.block, ∃ t,
        DeleteRun ops a.form a.live (CleanBlock.bare a.tree) p t hit exposed ∧ b.tree = t.tree := by
  cases eq : s.block with
  | none => simp [BlockState.Store.lines,eq] at mem
  | some b =>
    have eqData : s.lines = b.lines := by simp [BlockState.Store.lines,eq]
    obtain ⟨after,stored,ran⟩ := (BlockState.eraseCall hs s p).property.evaluated b (by simp [eq]) (eqData ▸ mem)
    obtain ⟨t,hit,fresh,exec,tree,_,_,iffHit,points,_⟩ := ran.eval
    exact ⟨hit,fresh,eqData ▸ iffHit,eqData ▸ points,b,by simp,after,stored,t,exec,tree⟩

def erase {σ ops rep φ C} (hs : Spec (σ := σ) ops rep φ C) (s : BlockState.Store rep) (p : Point)
    (member : p ∈ s.lines) : Erasure s :=
  let run := (BlockState.primary hs).erase s p
  let report := erasure_report hs s p member
  ⟨run.ret,report.choose,report.choose_spec.choose,run.time⟩

theorem erase_ok {σ ops rep φ C} (hs : Spec (σ := σ) ops rep φ C) (s : BlockState.Store rep) (p : Point)
    (member : p ∈ s.lines) :
    let z := erase hs s p member
    (z.hit = true ↔ p ∈ UpperChain s.lines) ∧ z.exposed = newlyVisible s.lines (s.lines.erase p) ∧
      z.block.lines = s.lines.erase p ∧ z.block.weight = s.weight ∧
      z.time+z.block.bank φ C ≤ s.bank φ C + BlockState.budget C*logBudget s.weight := by
  let eq := (erasure_report hs s p member).choose_spec.choose_spec
  let P := BlockState.primary hs
  exact ⟨eq.1,eq.2.1,P.erase_set s p member,P.erase_weight s p member,P.erase_cost s p member⟩

end DCH.Parametric.Outer

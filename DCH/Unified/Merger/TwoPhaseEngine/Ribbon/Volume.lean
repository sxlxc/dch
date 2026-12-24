module
public import DCH.Unified.Merger.TwoPhaseEngine.Ribbon.Witness
import Mathlib.Tactic

/-! A strip pays for its representative columns. The two extra tickets cover the cuts meeting an outer boundary. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Ribbon
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open DisjointCoreTwoPhase PerturbCmp Overlay DisjointCoreCreate.Anchors Set
open TieBookWrapper (Heap)
open ColumnRay Wing
open scoped Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {x : Data} {sd : Bool} {f : Heap} {τ : Params} {S T : Finset Point} {H : Finset Shortcut}
  {a b c d : Loc} {k j : Cut}

open FingerTree24Mut
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
variable {back : Bool} {cert : PointCertificate S T H} {j₀ : ColumnRay.Shot}
  {P Q : Point} {s t : State} {r r' : Fin 32}

open DisjointCoreCreate.Bridge (Consecutive)
variable {u v w m n : Loc} {R : State → Prop}

private def cols (T : Finset Point) (H : Finset Shortcut) (l r : ℝ) : Finset Point :=
  ((UpperChain (discretize T H)).filter fun p => decide (p.1 ∈ Ioo l r)).toFinset

private theorem card_cols (T : Finset Point) (H : Finset Shortcut) (l r : ℝ) :
    (cols T H l r).card = openColumns (UpperChain (discretize T H)) l r := by
  rw [cols,openColumns,List.countP_eq_length_filter,List.toFinset_card_of_nodup]
  exact List.Nodup.filter _ ((upperChain_increasing _).imp fun h e => h.ne (congrArg Prod.fst e))

private theorem in_cols {l r : ℝ} :
    P ∈ cols T H l r ↔ P ∈ ClippedChain T H ∧ P.1 ∈ Ioo l r := by
  simp [cols,ClippedChain,upperVertices,discretize_exact]

private inductive Pays (x : Data) (sd : Bool) (τ : Params) (T : Finset Point)
    (H : Finset Shortcut) (l r : ℝ) : Point → Bool × Option Point → Prop where
  | self {P : Point} : Pays x sd τ T H l r P (false,some P)
  | corner {P Q : Point} {k : Shortcut} {back : Bool} : Token x sd τ T H k back P Q → Pays x sd τ T H l r P (true,some Q)
  | outside {P Q : Point} {k : Shortcut} {back : Bool} : Token x sd τ T H k back P Q →
      (if back then r else l) ∈ k.extent (upperClosure T) → Pays x sd τ T H l r P (back,none)

private theorem Pays.unique (srf : Surface x sd f τ T H) {l r : ℝ} {q : Bool × Option Point}
    (a : Pays x sd τ T H l r P q) (b : Pays x sd τ T H l r Q q) : P = Q := by
  cases a <;> cases b
  · rfl
  · rename_i u c i m j d n
    have eq : c = j := by
      by_contra ne
      exact Set.disjoint_left.mp (srf.apart m.mem n.mem ne) m.edge n.edge
    subst j
    exact m.unique srf n (.inr rfl)
  · rename_i v c i m p w j n q
    have eq : c = j := by
      by_contra ne
      exact Set.disjoint_left.mp (srf.apart m.mem n.mem ne) p q
    subst j
    exact m.unique srf n (.inl rfl)

theorem Surface.volume (srf : Surface x sd f τ T H) (l r : ℝ) :
    openColumns (UpperChain (discretize (reps x sd τ) ∅)) l r ≤
    2 * openColumns (UpperChain (discretize T H)) l r + 2 := by
  rw [←card_cols,←card_cols]
  let out := (Finset.univ : Finset Bool) ×ˢ insert none ((cols T H l r).image some)
  let src := cols (reps x sd τ) ∅ l r
  have assign (P : Point) (m : P ∈ src) : ∃ q ∈ out, Pays x sd τ T H l r P q := by
    obtain ⟨mem,col⟩ := in_cols.mp m
    rw [srf.chain] at mem
    rcases srf.ticket mem with ok|⟨k,back,Q,p⟩
    · exact ⟨(false,some P),Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (in_cols.mpr ⟨ok,col⟩))⟩,.self⟩
    by_cases a : Q.1 ∈ Ioo l r
    · exact ⟨(true,some Q),Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (in_cols.mpr ⟨p.corner,a⟩))⟩,.corner p⟩
    refine ⟨(back,none),Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_insert_self ..⟩,.outside p ?_⟩
    have lt := p.strict
    cases back <;> simp [axis] at lt ⊢
    · exact (extent_connected k T).out p.edge p.inside
        ⟨le_of_not_gt fun gt => a ⟨gt,lt.trans col.2⟩,col.1.le⟩
    exact (extent_connected k T).out p.inside p.edge
      ⟨col.2.le,le_of_not_gt fun gt => a ⟨col.1.trans lt,gt⟩⟩
  let g (P : Point) := if h : P ∈ src then (assign P h).choose else (false,none)
  have ok (P : Point) (h : P ∈ src) : g P ∈ out ∧ Pays x sd τ T H l r P (g P) := by
    rw [show g P = (assign P h).choose by simp [g,h]]
    exact (assign P h).choose_spec
  have bound : src.card ≤ out.card := by
    apply Finset.card_le_card_of_injOn g (fun z m => (ok _ m).1)
    intro A m B n eq
    exact (ok _ m).2.unique srf (eq.symm ▸ (ok _ n).2)
  refine bound.trans ?_
  rw [show out.card = 2 * ((cols T H l r).image some).card + 2 by
    simp [out,Finset.card_insert_of_notMem,Finset.card_image_of_injective _ (Option.some_injective Point),
      Nat.left_distrib]]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 Finset.card_image_le) _

end DCH.Unified.Merger.TwoPhaseEngine.Ribbon

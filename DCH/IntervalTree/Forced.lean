module

public import DCH.IntervalTree.Witness
public import DCH.Bootstrap
import Mathlib.Tactic

/-! Ghost coins for the barrier argument of §3.6.3. Witness edges run
from a certificate owner to its old envelope neighbors. Removing a
witness deposits one coin in each affected owner's account. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree
open Finset Merger Envelope

structure Ledger where
  edges : Finset (Point × Point)
  coins : Finset Point

namespace Ledger

def row (s : Ledger) (q : Point) := (s.edges.filter fun e => e.1 = q).image Prod.snd

def column (s : Ledger) (w : Point) := (s.edges.filter fun e => e.2 = w).image Prod.fst

@[simp] theorem row_mem (s : Ledger) (q w : Point) : w ∈ s.row q ↔ (q,w) ∈ s.edges := by
  simp [row,Finset.mem_image]

@[simp] theorem column_mem (s : Ledger) (q w : Point) : q ∈ s.column w ↔ (q,w) ∈ s.edges := by
  simp [column,Finset.mem_image]

/-- A hidden line represented in this node either has a coin, or all of
its surviving witnesses are in its current block and enforce its span. -/
def Protected (s : Ledger) (block : Point → Finset Point) (span : Point → Set ℝ)
    (q : Point) : Prop :=
  q ∈ s.coins ∨ (s.row q ⊆ block q ∧ activity (s.row q) q ⊆ span q)

theorem must_pay {s : Ledger} {block span q} (cert : s.Protected block span q)
    (forced : ¬ activity (block q) q ⊆ span q) : q ∈ s.coins :=
  cert.resolve_right fun ⟨sub,fit⟩ => forced ((activity_antitone sub q).trans fit)

/-- Replace the obligations of selected old envelope lines. Only lines
actually hidden in the merge receive a new pair of witnesses. -/
def promote (s : Ledger) (old : List Point) (hidden : Finset Point) : Ledger :=
  ⟨(s.edges.filter fun e => e.1 ∉ hidden) ∪ ((pairs old).toFinset.filter fun e => e.1 ∈ hidden),s.coins⟩

theorem promote_row (s : Ledger) (old : List Point) (hidden : Finset Point) (q : Point) :
    (s.promote old hidden).row q = if q ∈ hidden then
      (((pairs old).toFinset.filter fun e => e.1 = q).image Prod.snd) else s.row q := by
  ext w
  by_cases h : q ∈ hidden <;> simp [promote,h,Finset.mem_image]

private theorem filtered_pairs (old : List Point) (w : Point) :
    ((pairs old).toFinset.filter fun e => e.2 = w) =
      ((pairs old).filter fun a => decide (a.2 = w)).toFinset := by ext; simp

theorem promote_load (s : Ledger) (old : List Point) (nd : old.Nodup) (hidden : Finset Point) (w : Point) :
    ((s.promote old hidden).column w).card ≤ (s.column w).card+2 := by
  let new := (((pairs old).toFinset.filter fun e => e.2 = w).image Prod.fst)
  have sub : (s.promote old hidden).column w ⊆ s.column w ∪ new := by
    intro q
    simp only [column_mem,promote,mem_union,mem_filter,List.mem_toFinset]
    rintro (h|h)
    · exact .inl h.1
    · exact .inr (mem_image.mpr ⟨(q,w),by simp [h.1],rfl⟩)
  have count : new.card ≤ 2 := by
    apply card_image_le.trans
    rw [filtered_pairs]
    exact (List.toFinset_card_le _).trans (promotion_load old nd w)
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left count _))

def eraseWitness (s : Ledger) (w : Point) : Ledger :=
  ⟨s.edges.filter fun e => e.1 ≠ w ∧ e.2 ≠ w, (s.coins.erase w) ∪ ((s.column w).erase w)⟩

theorem erase_protected (s : Ledger) {q w : Point} (ne : q ≠ w) {block span}
    (h : s.Protected block span q) :
    (s.eraseWitness w).Protected (fun a => (block a).erase w) span q := by
  by_cases charged : q ∈ s.column w
  · exact .inl (mem_union_right _ (mem_erase.mpr ⟨ne,charged⟩))
  obtain has | ⟨sub,fit⟩ := h
  · exact .inl (mem_union_left _ (mem_erase.mpr ⟨ne,has⟩))
  have same : (s.eraseWitness w).row q = s.row q := by
    ext a
    have hn := mt (column_mem s q w).mpr charged
    simp [eraseWitness,ne]; grind
  refine .inr ⟨?_,same ▸ fit⟩
  rw [same]
  intro a ha
  exact mem_erase.mpr ⟨fun eq => charged ((column_mem ..).mpr ((row_mem ..).mp (eq ▸ ha))),sub ha⟩

theorem erase_coins (s : Ledger) (w : Point) :
    (s.eraseWitness w).coins.card ≤ s.coins.card+(s.column w).card :=
  (card_union_le ..).trans (Nat.add_le_add (card_le_card (erase_subset ..)) (card_le_card (erase_subset ..)))

/-- Reset a promoted block at a barrier rank. Outside witnesses are kept
provided they belong to other blocks. Only new deposits can increase the bank. -/
def barrier (s : Ledger) (B : Finset Point) : Ledger :=
  ⟨s.edges.filter fun e => e.1 ∉ B ∧ e.2 ∉ B,s.coins ∪ B⟩

theorem barrier_zero (s : Ledger) {w : Point} {B : Finset Point} (h : w ∈ B) :
    (s.barrier B).column w = ∅ := by ext; simp [barrier,h]

def spend (s : Ledger) (q : Point) : Ledger := ⟨s.edges.filter fun e => e.1 ≠ q,s.coins.erase q⟩

inductive Event
  | promote (envelope : List Point) (block hidden : Finset Point)
  | barrier (block : Finset Point)
  | erase (w : Point)
  | forced (q : Point)

def Event.apply (s : Ledger) : Event → Ledger
  | .promote old _ tags => s.promote old tags
  | .barrier B => s.barrier B
  | .erase w => s.eraseWitness w
  | .forced p => s.spend p

def Event.cost : Event → ℕ | .forced _ => 1 | _ => 0

def Event.deposit (s : Ledger) : Event → ℕ
  | .erase w => (s.column w).card
  | .barrier B => B.card
  | _ => 0

def Event.enabled (s : Ledger) : Event → Prop | .forced p => p ∈ s.coins | _ => True

theorem Event.credit (s : Ledger) (e : Event) (h : e.enabled s) :
    (e.apply s).coins.card + e.cost ≤ s.coins.card + e.deposit s := by
  cases e with
  | promote => simp [apply,cost,Ledger.promote,deposit]
  | barrier B => simpa [apply,cost,Ledger.barrier,deposit] using card_union_le s.coins B
  | erase w => simpa [apply,cost,deposit] using erase_coins s w
  | forced p => simpa [apply,cost,spend,deposit] using (card_erase_add_one h).le

theorem issue_neighbors (s : Ledger) {old : List Point} {H S T : Finset Point} {q : Point}
    {A B : List Point} (cut : old = A++q::B) (nd : old.Nodup) (hidden : q ∈ H)
    (ok : (links A q B).Valid S) (within : S ⊆ T) {span : Point → Set ℝ}
    (fits : activity S q ⊆ span q) :
    (s.promote old H).Protected (fun _ => T) span q := by
  have exactRow : (s.promote old H).row q = witnesses (links A q B) := by
    rw [promote_row,ite_eq_left hidden]
    subst old
    ext w
    simp [Finset.mem_image,pairs_witness nd]
  have spec := witness_activity _ ok
  have eq : activity (witnesses (links A q B)) q = activity S q := spec.2.2
  exact .inr ⟨exactRow ▸ spec.1.trans within,by rwa [exactRow,eq]⟩

/-- Per-line accounting over the actual promotion and barrier edits.
Tracking all repeated promotions since the last barrier is sufficient,
even if the owner lost several old witnesses at previous deletions. -/
def Event.age (e : Event) (w : Point) (n : ℕ) : ℕ :=
  match e with
  | .promote _ block _ => if w ∈ block then n+1 else n
  | .barrier B => if w ∈ B then 0 else n
  | _ => n

def Event.validEnvelope : Event → Prop
  | .promote old block _ => old.Nodup ∧ ∀ q ∈ old, q ∈ block
  | _ => True

theorem Event.load (s : Ledger) (e : Event) (w : Point) (n : ℕ)
    (ok : e.validEnvelope) (before : (s.column w).card ≤ 2*n) :
    ((e.apply s).column w).card ≤ 2*(e.age w n) := by
  cases e with
  | promote old B H =>
    by_cases hit : w ∈ B
    · simpa [Event.apply,Event.age,hit,Nat.mul_add] using (s.promote_load old ok.1 H w).trans (Nat.add_le_add_right before 2)
    · have sub : ((s.promote old H).column w) ⊆ s.column w := by
        intro q; simp [Ledger.promote,pair_target (fun hw => hit (ok.2 w hw))]
        tauto
      simpa [Event.apply,Event.age,hit] using (card_le_card sub).trans before
  | barrier B =>
    by_cases h : w ∈ B
    · simp [Event.apply,Event.age,h,barrier_zero]
    · have sub : ((s.barrier B).column w) ⊆ s.column w := by
        intro q; simp [Ledger.barrier,h]; tauto
      simpa [Event.apply,Event.age,h] using (card_le_card sub).trans before
  | erase x =>
    have sub : ((s.eraseWitness x).column w) ⊆ s.column w := by
      intro q; simp [eraseWitness]; tauto
    exact (card_le_card sub).trans before
  | forced p =>
    have sub : ((s.spend p).column w) ⊆ s.column w := by
      intro q; simp [spend]; tauto
    exact (card_le_card sub).trans before

/-- Route every deposited coin to its actual recipient at a barrier or a
deletion. Time for a forced relocation of an already visible neighbor is
accounted separately by the two-neighbor lemma. -/
def Event.advance (s : Ledger) : List Event → Ledger
  | [] => s
  | e::es => advance (e.apply s) es

def Event.checked (s : Ledger) : List Event → Prop
  | [] => True
  | e::es => e.enabled s ∧ checked (e.apply s) es

def Event.payments (s : Ledger) : List Event → ℕ
  | [] => 0
  | e::es => e.deposit s + payments (e.apply s) es

theorem trace_credit (s : Ledger) (es : List Event) (ok : Event.checked s es) :
    (Event.advance s es).coins.card + (es.map Event.cost).sum ≤ s.coins.card + Event.payments s es := by
  induction es generalizing s with
  | nil => simp [Event.advance,Event.payments]
  | cons e es ih =>
    have own := e.credit s ok.1
    have later := ih (e.apply s) ok.2
    simp only [Event.advance,Event.payments,List.map_cons,List.sum_cons]
    omega

def eventsFor (e : Event) : List Point :=
  match e with
  | .barrier B => B.toList
  | _ => []

def barrierTotal (es : List Event) := ((es.map eventsFor).flatten).length

def deletions (es : List Event) := (es.filter (fun e => match e with | .erase _ => true | _ => false)).length

/-- The age parameter ranges over original insertion handles. A trace
records the old envelope on each promotion. Only deleted lines need the
specified distance cap; intermediate ranks may be arbitrarily large. -/
def Ranked (limit : ℕ) (age : Point → ℕ) : List Event → Prop
  | [] => True
  | e::es => e.validEnvelope ∧ (∀ w, e = .erase w → age w ≤ limit) ∧
      Ranked limit (fun w => e.age w (age w)) es

theorem payments_ranked (s : Ledger) (age : Point → ℕ) (es : List Event) (limit : ℕ)
    (initial : ∀ w, (s.column w).card ≤ 2*age w) (ranks : Ranked limit age es) :
    Event.payments s es ≤ barrierTotal es + 2*limit*deletions es := by
  induction es generalizing s age with
  | nil => simp [Event.payments,barrierTotal,deletions]
  | cons e es ih =>
    obtain ⟨valid,cap,tail⟩ := ranks
    have rest := ih (e.apply s) (fun w => e.age w (age w))
      (fun w => e.load s w _ valid (initial w)) tail
    simp only [Event.payments]
    cases e with
    | erase w =>
      have hw := (initial w).trans (Nat.mul_le_mul_left 2 (cap w rfl))
      simp only [Event.deposit,deletions,List.filter_cons_of_pos,List.length_cons,barrierTotal,
        List.map_cons,eventsFor,List.flatten_cons,List.nil_append,Nat.mul_add,Nat.mul_one] at *
      omega
    | _ => first | solve | simp_all [Event.deposit,barrierTotal,eventsFor,deletions] | (simp_all [Event.deposit,barrierTotal,eventsFor,deletions]; omega)

theorem barrier_total_bound (es : List Event) (U : Finset Point) (b : ℕ)
    (used : ∀ e ∈ es, ∀ q ∈ eventsFor e, q ∈ U)
    (cap : ∀ q ∈ U, ((es.map eventsFor).flatten).count q ≤ b) : barrierTotal es ≤ U.card*b := by
  let deposits := (es.map eventsFor).flatten
  have inside : deposits.toFinset ⊆ U := by
    intro q hq
    obtain ⟨ls,hm,hq⟩ := List.mem_flatten.mp (List.mem_toFinset.mp hq)
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
    exact used e he q hq
  have sum (ls : List Point) (hin : ls.toFinset ⊆ U) : ∑ q ∈ U, ls.count q = ls.length := by
    induction ls with
    | nil => simp
    | cons a xs ih =>
      have ha : a ∈ U := hin (List.mem_toFinset.mpr List.mem_cons_self)
      have tail : xs.toFinset ⊆ U := fun q hq => hin (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp hq)))
      simp [List.count_cons,Finset.sum_add_distrib,ha,ih tail]
  change deposits.length ≤ U.card*b
  rw [←sum deposits inside]
  simpa using Finset.sum_le_sum cap

/-- Forced moves of resurfacing hidden lines, for an epoch with at most b
barrier deposits per handle and a rank gap of at most h/(b+1)+1 at deletion.
The two input bounds on the rank schedule are independent of costs. -/
theorem forced_moves (es : List Event) (U : Finset Point) (b h : ℕ)
    (legal : Event.checked ⟨∅,∅⟩ es)
    (rank : Ranked (h/(b+1)+1) (fun _ => 0) es)
    (used : ∀ e ∈ es, ∀ q ∈ eventsFor e, q ∈ U)
    (perHandle : ∀ q ∈ U, ((es.map eventsFor).flatten).count q ≤ b) :
    (es.map Event.cost).sum ≤ U.card*b + 2*(h/(b+1)+1)*deletions es := by
  have balance := trace_credit ⟨∅,∅⟩ es legal
  have deposits := payments_ranked ⟨∅,∅⟩ (fun _ => 0) es _ (by simp [column]) rank
  have bar := barrier_total_bound es U b used perHandle
  simp only [card_empty,zero_add] at balance
  omega

end Ledger
end DCH.IntervalTree

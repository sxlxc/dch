module

public import DCH.IntervalTree.SecondaryTrace
import Mathlib.Tactic

/-! Physical secondary-call histories and their fixed-epoch bound. The
same trace supplies the work, the endpoint key stream and the failed
span-test counter. Historic catalogs may differ at each publication. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Maintenance
open Parametric Kinetic BTree Cslib.Algorithms.Lean BucketMemory
open scoped Classical
variable {H : Type} {D : ℕ→ℕ}

namespace SecondaryCall

inductive History (hp : VerticalHeap H D) (point : ℕ→Point) (tag : Point→ℕ) (j : ℕ) :
    Mutable H → List SecondaryCall → Mutable H → ℕ → ℕ → Prop where
  | nil (s) : History hp point tag j s [] s 0 0
  | cons {s t rest time forced} {a : SecondaryCall} (valid : Legal hp point tag j s a)
      (tail : History hp point tag j (a.exec hp point tag j s).ret rest t time forced) :
      History hp point tag j s (a::rest) t ((a.exec hp point tag j s).time+time) (a.fails hp point tag j s+forced)

def run (hp : VerticalHeap H D) (point : ℕ→Point) (tag : Point→ℕ) (j : ℕ) :
    Mutable H → List SecondaryCall → TimeM ℕ (Mutable H)
  | s, [] => ⟨s,0⟩
  | s, a::as =>
    let first := a.exec hp point tag j s
    let tail := run hp point tag j first.ret as
    ⟨tail.ret,first.time+tail.time⟩

def sumFails (hp : VerticalHeap H D) (point : ℕ→Point) (tag : Point→ℕ) (j : ℕ) :
    Mutable H → List SecondaryCall → ℕ
  | _, [] => 0
  | s, a::as => a.fails hp point tag j s+sumFails hp point tag j (a.exec hp point tag j s).ret as

def LegalTrace (hp : VerticalHeap H D) (point : ℕ→Point) (tag : Point→ℕ) (j : ℕ) :
    Mutable H → List SecondaryCall → Prop
  | _, [] => True
  | s, a::as => a.Legal hp point tag j s ∧ LegalTrace hp point tag j (a.exec hp point tag j s).ret as

theorem LegalTrace.history {hp : VerticalHeap H D} {point tag j} {as : List SecondaryCall} {s : Mutable H}
    (valid : LegalTrace hp point tag j s as) :
    let out := run hp point tag j s as
    History hp point tag j s as out.ret out.time (sumFails hp point tag j s as) := by
  induction as generalizing s with
  | nil => exact .nil _
  | cons a as ih => exact .cons valid.1 (ih valid.2)

theorem History.result {hp : VerticalHeap H D} {point tag j s as t time forced}
    (v : History hp point tag j s as t time forced) :
    let out := run hp point tag j s as
    out.ret=t ∧ out.time=time ∧ sumFails hp point tag j s as=forced := by
  induction v with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons valid tail ih => exact ⟨ih.1,congrArg (_+·) ih.2.1,congrArg (_+·) ih.2.2⟩

theorem History.one {j hp point tag s a} (v : Legal (H:=H) (D:=D) hp point tag j s a) :
    History hp point tag j s [a] (a.exec hp point tag j s).ret
      (a.exec hp point tag j s).time (a.fails hp point tag j s) := by
  simpa only [Nat.add_zero] using History.cons v (.nil _)

theorem History.append {j hp point tag s t u xs ys t₁ t₂ f₁ f₂}
    (first : History (H:=H) (D:=D) hp point tag j s xs t t₁ f₁)
    (second : History hp point tag j t ys u t₂ f₂) :
    History hp point tag j s (xs++ys) u (t₁+t₂) (f₁+f₂) := by
  induction first with
  | nil => simpa using second
  | cons valid tail ih =>
    simpa only [List.cons_append,Nat.add_assoc] using History.cons valid (ih second)

def bill (hp : VerticalHeap H D) (tag : Point→ℕ) (j : ℕ) (as : List SecondaryCall) (forced : ℕ) :=
  ((as.map chunks).sum)*(20*j+9)+((as.map (volume tag)).sum)*(6*rate hp (2*j^4)+60)+6*as.length+
  (as.map erased).sum*(48+(6*hp.factor+32)*logBudget (j^4))+
  ((as.map erased).sum+forced)*(hp.factor*(D (j^4)+1))

theorem bill_cons (hp : VerticalHeap H D) (tag : Point→ℕ) (j : ℕ) (a : SecondaryCall) (as : List SecondaryCall) (f t : ℕ) :
    bill hp tag j (a::as) (f+t)=a.fee hp tag j f+bill hp tag j as t := by
  simp only [bill,fee,List.map_cons,List.sum_cons,List.length_cons]; ring

theorem History.price {j hp point tag s t as time fs} (run : History (H:=H) (D:=D) hp point tag j s as t time fs)
    (hj : 256≤j) (mon : Monotone D) (past : List ℝ)
    (track : s.endpoints=(Addressed.run (degree j) past).ret)
    (room : past.length+(as.flatMap endpoints).length≤2^(j+6)) :
    let next := (as.flatMap endpoints).reverse++past
    t.endpoints=(Addressed.run (degree j) next).ret ∧
    ∃ nodes : Finset ℕ, ∀ U, nodes ⊆ U →
      time+bank hp (2*j^4) U t.db+clock hp j past ≤ bank hp (2*j^4) U s.db+clock hp j next+bill hp tag j as fs := by
  induction run generalizing past with
  | nil s => exact ⟨track,∅,fun _ _ => by simp [bill]⟩
  | @cons s t rest time forced a valid tail ih =>
    let touched := a.support j s past
    let middle := a.endpoints.reverse++past
    have room₁ : past.length+a.endpoints.length≤2^(j+6) := by
      simp only [List.flatMap_cons,List.length_append] at room; omega
    have room₂ : middle.length+(rest.flatMap endpoints).length≤2^(j+6) := by
      simp only [List.flatMap_cons,List.length_append] at room
      simp only [middle,List.length_append,List.length_reverse]; omega
    have atMid := (valid.price hj mon past touched track room₁ (Finset.Subset.refl _)).1
    obtain ⟨last,nodes,later⟩ := ih middle atMid room₂
    have history : ((a::rest).flatMap endpoints).reverse++past=(rest.flatMap endpoints).reverse++middle := by
      simp [middle,List.reverse_append]
    rw [history]
    refine ⟨last,touched ∪ nodes,?_⟩
    intro U sub
    have first := (valid.price hj mon past U track room₁ (fun _ m => sub (Finset.mem_union_left _ m))).2
    change _+_+clock hp j past≤_+clock hp j middle+_ at first
    have next := later U (fun _ m => sub (Finset.mem_union_right _ m))
    rw [bill_cons]
    omega

theorem empty_bank (hp : VerticalHeap H D) (U : Finset ℕ) (cap : ℕ) :
    bank hp cap U (start hp).db=0 := by
  have emptyExtra (u : ℕ) : Registry.extra Registry.empty u=∅ := by
    ext i; rw [((Registry.populations Registry.empty_valid u).2.2.1 i)]
    simp [Registry.empty,Incidence.empty]
  simp [start,bank,credit,BucketMemory.empty,bad,emptyExtra,SecondaryStore.credit,SecondaryStore.empty,hp.empty_credit,Rebuild.Epoch.potential]

theorem stream_length (as : List SecondaryCall) :
    (as.flatMap endpoints).length=2*(as.map chunks).sum := by
  induction as with
  | nil => rfl
  | cons a rest ih => simp [ih,endpoints_length,Nat.mul_add]

theorem History.epoch {j hp point tag t as time fs} (run : History (H:=H) (D:=D) hp point tag j (start hp) as t time fs)
    (hj : 256≤j) (mon : Monotone D) (room : 2*(as.map chunks).sum≤2^(j+6)) :
    time≤(1100001*(800*hp.factor+4000))*(2*(as.map chunks).sum+2^j)*j+bill hp tag j as fs := by
  have room' : (as.flatMap endpoints).length≤2^(j+6) := by rwa [stream_length]
  obtain ⟨_,U,all⟩ := run.price hj mon [] rfl (by simpa using room')
  have pay := all U (Finset.Subset.refl _)
  simp only [empty_bank,Nat.zero_add,List.append_nil] at pay
  have cap := clock_small hp hj (as.flatMap endpoints).reverse (by simpa using room')
  rw [List.length_reverse,stream_length] at cap
  omega

end SecondaryCall
end DCH.IntervalTree.Maintenance

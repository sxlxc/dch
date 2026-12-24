module

public import DCH.Unified.Merger.SiteWorklist.Tally
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

namespace Active
open DCH.Merger Inversion
open FingerTree24Mut (C_pot_del)
variable {S T : Finset Point} {H : Finset Shortcut} {d : Atlas S T H}
    {base : Rows 10} {valid : Site → Prop} {s : Memory} {x : Site} {xs ys : List Site}

def loop : Machine := repeatWhileNeq (bank 32) (bank 33) (bank 33) routine

def Permitted (x : Site) (a : Action) : Prop :=
  match a with
  | .walk _ | .reopen => x.cell.polarity = false
  | _ => True

theorem permitted {s : Memory} {x : Site} {a b : Row} (nil : (view s).reg 33 = .nil) :
    Permitted x (selected s x a b) := by
  cases pol : x.cell.polarity <;>
    simp +decide [selected,decideStep,Test.pick,normal,invert,fields,Store.put,nil,
      pol,Splitter.bitWord] <;> split_ifs <;> simp [Permitted,pol]

/-- Trace order is emission order. A right-end walk may emit a band
before its left neighbor, so this list is not a spatial sorting. -/
inductive History (read : Decoder S T H) :
    Rows 10 → List Site → Rows 10 → List Site → ℕ → Prop
  | done {f} : History read f [] f [] 0
  | step {f x act g kids bands xs h rest cost bill}
      (move : Move (read f) f x act g kids bands) (mode : Permitted x act)
      (rows : ∃ a b, Descriptors f x a b)
      (fee : Fee f x act cost)
      (more : History read g (kids++xs) h rest bill) :
      History read f (x::xs) h (bands++rest) (cost+overhead+bill)

variable {read : Decoder S T H} {owed : Word → Bool} {legal : Invariant}

theorem ledger {k z p cost q w kids tail rest bands bill : ℕ}
    (one : k+rate*(kids+bands) ≤ rate*p+cost)
    (two : w+rate*rest ≤ rate*(kids+tail)+bill+1)
    (a : z = 21+1+(k+decideStep.depth)) (b : q = cost+overhead+bill) :
    z+2+w+rate*(bands+rest) ≤ rate*(p+tail)+q+1 := by
  rw [Nat.mul_add] at one two
  rw [Nat.mul_add,Nat.mul_add,b,overhead]
  omega

theorem activeLoop_runs (laws : Discipline read owed legal) {s : Memory} {base : Rows 10} {xs ys : List Site}
    (st : Stacks base (view s) xs ys) (ok : ∀ x ∈ xs, legal base x) :
    ∃ t f result work bill,
      loop.Runs s t work (capacity owed base xs ys) ∧
      History read base xs f result bill ∧
      (∃ n m v, Tally read owed base xs f result bill n m v) ∧
      Stacks f (view t) [] (result.reverse++ys) ∧
      work+rate*reserve result ≤ rate*reserve xs+bill+1 := by
  cases xs with
  | nil =>
    obtain ⟨n,g,out,h⟩ := st
    generalize ptr : (view s).reg 32 = w at h
    generalize heap : (view s).heap = f at h
    cases h
    have eq : s.reg (bank 32) = s.reg (bank 33) := ptr.trans n.symm
    have sz : s.size ≤ capacity owed base [] ys := by
      have le := out.space
      change (view s).heap.keys.card ≤ _
      rw [heap,capacity,spaceRate,Nat.add_mul]
      simp only [mass,budget,List.map_nil,List.sum_nil,zero_add,mul_zero,add_zero] at le ⊢
      omega
    exact ⟨s,base,[],1,0,(whileNeq_done eq).mono le_rfl sz,.done,⟨_,_,_,.done⟩,
      ⟨n,g,out,by rw [ptr,heap];exact .nil⟩,by simp [reserve]⟩
  | cons x xs =>
    have ne : s.reg (bank 32) ≠ s.reg (bank 33) := by
      obtain ⟨n,_,_,h⟩ := st
      change (view s).reg 32 ≠ (view s).reg 33
      generalize (view s).reg 32 = w at h ⊢
      generalize (view s).heap = f at h
      cases h
      simp [n]
    have top := ok x List.mem_cons_self
    obtain ⟨a,b,valid,ds,pre,charge⟩ := laws.prepare base x top s st.1
    obtain ⟨u,k,go,out⟩ := routine_runs st ds pre
    obtain ⟨g,kids,bands,cost,m,post,fee,pay⟩ := out.invoice
    obtain ⟨dec,lower,rev⟩ := m.smaller charge xs ys
    have good : ∀ y ∈ kids++xs, legal g y := by
      intro y hy
      rcases List.mem_append.mp hy with h|h
      · exact laws.preserve base x top _ _ _ _ charge m y h
      exact laws.grow base g m.grow y (ok y (.tail _ h))
    obtain ⟨t,f,rest,w,bill,run,trace,⟨_,_,_,tally⟩,last,paid⟩ := activeLoop_runs laws post good
    have peak : s.size+room x+3 ≤ capacity owed base (x::xs) ys := Stacks_peak st
    have := go.output_size
    obtain ⟨_,_,extra⟩ := fee.expense
    refine ⟨t,f,bands++rest,_,_,(whileNeq_step ne go run).mono le_rfl (by omega),
      .step m (permitted st.1) ⟨_,_,ds⟩ fee trace,⟨_,_,_,.step m charge extra tally⟩,
      by simpa only [List.reverse_append,List.append_assoc,rev] using last,?_⟩
    rw [reserve_append] at paid ⊢
    exact ledger pay paid rfl rfl
termination_by budget owed xs
decreasing_by subst_vars; exact dec

end Active

end DCH.Unified.Merger.SiteWorklist

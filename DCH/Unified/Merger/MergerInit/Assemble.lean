module

public import DCH.Unified.Merger.MergerInit.Save
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

abbrev BuildRegs := Family.Total + Packed.Size
def buildRoot := Fin.castAdd Packed.Size (Fin.castAdd Family.Size bothRoot)
def scratchSlots := leftSlots Packed.Size Family.allSlots
def saved := Banks.right Family.Total Packed.Size
def assemble := Connect.link Family.program Packed.save (Packed.eReg Packed.cutIn) Packed.wires

structure Assembled (I : Inputs) (s : Store BuildRegs 10) (base : Rows 10) : Prop where
  geom : Family.Geometry I
  rows : ∃ e, e.Disjoint base ∧ Packed.Lists ∅ e (Packed.view I (fun i => s.reg (saved i))) ∧
    Piles (e ∪ base) s.heap (heads s.reg scratchSlots)

private theorem combine {I : Inputs} {f : Rows 10} {v : Store Family.Total 10} {t : Store Packed.Size 10}
    (a : Family.Products I v f)
    (b : ∃ e, e.Disjoint f ∧ Packed.Lists ∅ e (Packed.view I t.reg) ∧
      Piles (e ∪ f) t.heap (heads v.reg Family.allSlots)) :
    Assembled I (Banks.store v.reg t.reg t.heap) f := by
  obtain ⟨e,d,l,p⟩ := b
  refine ⟨a.geometry,e,d,?_,?_⟩
  · simp only [saved,Banks.right_reg];exact l
  rw [scratchSlots,heads_left];exact p

private theorem bindSave {m n : ℕ} {s : Store (m+n) 10} {p : Routine m 10} {q : Routine n 10}
    (g : Fin n) (xs : List (Connect.Link m n)) (e : xs.length = 6)
    (R : Store (m+n) 10 → Prop) (a b k : ℕ) (pos : 0 < k)
    (v : Store m 10) (t : Store n 10)
    (one : p.Runs s.base v (a*k) (s.size+408*k))
    (two : q.Runs ⟨Connect.load v.reg s.extra xs,v.heap⟩ t (b*k) (v.size+208*k))
    (res : R (Banks.store v.reg t.reg t.heap)) :
    ∃ t, (Connect.link p q g xs).Runs s t ((a+b+14)*k) (s.size+616*k) ∧ R t := by
  have run := Connect.link_runs (b:=s.extra) g xs one two
  rw [show Banks.store (s.base (R:=m) (K:=n)).reg s.extra s.base.heap = s from Store.extend_base s,e] at run
  have := one.output_size
  exact ⟨_,run.mono (by rw [Nat.add_mul,Nat.add_mul];omega) (by omega),res⟩

theorem assemble_runs {d : Directory} {I : Inputs} {root : ℕ} {loc : LocatorTable}
    {base : Rows 10} (s : Store BuildRegs 10) (leg : I.Legal)
    (src : Sources d root I loc base) (inc : Seed.Contains base s.heap)
    (ptr : s.reg buildRoot = .ptr root) :
    let n := 1+I.left.length+I.right.length
    ∃ t, assemble.Runs s t ((((2*dirRate+3)+(82*Renew.localRate+13)+10)+(2*(4*symCmpXClock+4700)+1)+14)*n) (s.size+616*n) ∧ Assembled I t s.heap := by
  let u := s.base (R:=Family.Total) (K:=Packed.Size)
  let b := s.extra (R:=Family.Total) (K:=Packed.Size)
  obtain ⟨v,one,p⟩ := Family.program_runs u leg src inc ptr
  obtain ⟨t,two,q⟩ := Packed.fromProducts p b
  exact bindSave (m:=Family.Total) (n:=Packed.Size) (s:=s) (p:=Family.program) (q:=Packed.save)
    (Packed.eReg Packed.cutIn) Packed.wires rfl (fun t => Assembled I t s.heap)
    ((2*dirRate+3)+(82*Renew.localRate+13)+10) (2*(4*symCmpXClock+4700)+1) _ (by omega) v t one two (combine (t:=t) p q)

end DCH.Unified.Merger.MergerInit

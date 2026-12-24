module

public import DCH.Queries.Machine.Public
import Mathlib.Tactic

/-! Dispatch the five native operations from their specified ABI tags. Tag
comparisons touch only a private temporary register. -/

@[expose] public section
noncomputable section
namespace DCH.Primal.Physical
open PointerMachine Workspace Sampling

def extendedProgram (P : Routine (OuterRegs K) F) : HullProgram :=
  ⟨P.machine,P.first,⟨io,fun _ _ e => Fin.castAdd_inj.mp (Fin.castAdd_inj.mp e)⟩⟩

def dispatchReg : Fin (OuterRegs K) := slot (slotX (index original))

def chooseTag (tag : ℕ) (yes no : Routine (OuterRegs K) F) : Routine (OuterRegs K) F :=
  Routine.seq (io 0) ((Assignment.constant tag dispatchReg).routine F)
    (Routine.branch (.equal (io 0) dispatchReg) yes no)

theorem chooseTag_runs {tag actual : ℕ} {yes no : Routine (OuterRegs K) F} {s : OuterMem K F} {post : OuterMem K F → Prop}
    (input : s.reg (io 0)=.scalar actual)
    (ok : ∀ z : OuterMem K F, z.base=s.base →
      ∃ u, (if actual=tag then yes else no).Runs z u cost peak ∧ post u) :
    ∃ u, (chooseTag tag yes no).Runs s u (cost+3) peak ∧ post u := by
  let z := s.put dispatchReg (.scalar tag)
  have base : z.base=s.base := by
    simp only [z,Store.base,Store.put,Store.mk.injEq,and_true]
    funext j
    exact Function.update_of_ne (leftSlot j _) ..
  obtain ⟨u,go,h⟩ := ok z base
  have load : ((Assignment.constant (↑tag) dispatchReg).routine F).Runs s z 1 s.size := Assignment.runs rfl
  have eq : z.reg (io 0)=.scalar actual := by
    change z.base.reg (port 0)=_
    rw [base]
    exact input
  have set_ : z.reg dispatchReg=.scalar tag := by simp [z,Store.put]
  have cap : s.size≤peak := go.input_size
  by_cases b : actual=tag
  · have cmp : (Comparison.equal (io 0) dispatchReg).target z=some true := by simp [Comparison.target,eq,set_,b]
    simp only [b,ite_true] at go
    exact ⟨_,(Routine.seq_runs (io 0) load (Routine.branch_runs cmp go)).mono (by omega) (by simpa [z,Store.size,Store.put] using cap),h⟩
  · have cmp : (Comparison.equal (io 0) dispatchReg).target z=some false := by simp [Comparison.target,eq,set_,b]
    simp only [b,ite_false] at go
    exact ⟨_,(Routine.seq_runs (io 0) load (Routine.branch_runs cmp go)).mono (by omega) (by simpa [z,Store.size,Store.put] using cap),h⟩

def dispatcher (ins del ext boundary : Routine (OuterRegs K) F) :=
  chooseTag 0 ins (chooseTag 1 del (chooseTag 2 ext boundary))

def selectOp (ins del ext boundary : Routine (OuterRegs K) F) : HullOp → Routine (OuterRegs K) F
  | .insert _ => ins
  | .delete _ => del
  | .extreme _ => ext
  | .tangent _ | .neighbor _ => boundary

theorem dispatcher_runs {ins del ext boundary : Routine (OuterRegs K) F} {s : OuterMem K F} {post : OuterMem K F → Prop} (op : HullOp)
    (input : s.reg (io 0)=.scalar (HullProgram.input op).1)
    (ok : ∀ z : OuterMem K F, z.base=s.base → ∃ u, (selectOp ins del ext boundary op).Runs z u cost peak ∧ post u) :
    ∃ u, (dispatcher ins del ext boundary).Runs s u (cost+9) peak ∧ post u := by
  let tag := (HullProgram.input op).1
  have itag {z : OuterMem K F} (h : z.base=s.base) : z.reg (io 0)=.scalar tag :=
    (congrArg (fun m : Memory K F => m.reg (port 0)) h).trans input
  have route {z : OuterMem K F} (hz : z.base=s.base) :
      ∃ u, (if tag=0 then ins else if tag=1 then del else if tag=2 then ext else boundary).Runs z u cost peak ∧ post u := by
    cases op <;> exact ok z hz
  apply chooseTag_runs input
  intro x hx
  by_cases b₀ : tag=0
  · obtain ⟨u,r,p⟩ := route hx
    simp only [b₀,ite_true] at r
    exact ⟨u,by simpa only [←show tag=(HullProgram.input op).1 from rfl,b₀,ite_true] using (r.mono (show cost≤cost+6 by omega) le_rfl),p⟩
  · simp only [show (HullProgram.input op).1=tag from rfl,b₀,ite_false]
    apply chooseTag_runs (itag hx)
    intro y hy
    by_cases b₁ : tag=1
    · obtain ⟨u,r,p⟩ := route (hy.trans hx)
      simp only [b₁,ite_true] at r
      simp only [b₁,ite_true]
      exact ⟨u,r.mono (by omega) le_rfl,p⟩
    · simp only [b₁,ite_false]
      apply chooseTag_runs (itag (hy.trans hx))
      intro z hz
      simpa only [b₀,b₁,ite_false] using route (hz.trans (hy.trans hx))

end DCH.Primal.Physical

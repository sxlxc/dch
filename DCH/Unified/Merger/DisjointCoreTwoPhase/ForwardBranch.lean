module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ForwardHit
public import DCH.Unified.Merger.DisjointCoreTwoPhase.PhaseBank
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Phase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open Dispatch Crossing
open scoped Classical

variable {s u t a : State} {z : SiteData} {p q l r w : Word} {act : Action}
    {sites : List SiteData} {spent : ℕ}

/-- A walk hit always has an extra physical write. The branch output
describes the trimmed site immediately before those allocations. -/
inductive ForwardOutput (s u a : State) (z : SiteData) (l r w : Word) :
    Action → List SiteData → ℕ → Prop
  | ordinary {act : Action} {sites : List SiteData} {spent : ℕ} (out : LocalOutput s u a z l r w act sites spent)
      (no : ∀ b, act ≠ .walk b) : ForwardOutput s u a z l r w act sites spent
  | miss {b n f} {p q : Word} (nil : Walk.target u z b = .nil)
      (data : Walk.NoContact u z b p q l r w n f)
      (out : LocalOutput s u a z l r w (.walk b) [Walk.fragment z] 0) :
      ForwardOutput s u a z l r w (.walk b) [Walk.fragment z] 0
  | hit {b y} {t : State} {c v i j k h phy pool es xs}
      (out : LocalOutput s u t z l r w (.walk b) [y] 0)
      (result : Result t z y b c l r w) (same : y.addr = z.addr)
      (event : Emitted t c b v phy pool es xs) (rows : Fragment t a b c v i j k h) : ForwardOutput s u a z l r w (.walk b) [y] 0

theorem ForwardOutput.output (h : ForwardOutput s u a z l r w act sites spent) :
    ∃ t, LocalOutput s u t z l r w act sites spent := by
  cases h with
  | ordinary out | miss _ _ out | hit out => exact ⟨_,out⟩

theorem ForwardOutput.fixed (h : ForwardOutput s u a z l r w act sites spent) (i : Fin R_core)
    (p : i ≠ arg 2) (q : i ≠ arg 3) (e : i ≠ Emit.source 3) (k : i ≠ arg 7) :
    saved a i = saved u i := by
  cases h with
  | ordinary out | miss _ _ out => exact out.fixed i q e k
  | @hit b _ _ _ _ _ _ _ _ _ _ _ _ out _ _ _ rows =>
    have ne : i ≠ destination b := by cases b;exact q;exact p
    rw [rows.bank,Function.update_of_ne ne,out.fixed i q e k]

def forwardSpace (z : SiteData) (act : Action) :=
  extraSpace z act + match act with | .walk _ => 4 | _ => 0

theorem forwardBranch_runs (pop : Popped s u z p q l r w)
    (input : LocalInput s u z p q l r w act) :
    ∃ a k sites spent, (forwardBranch act).Runs u a k (s.size + forwardSpace z act) ∧
      ForwardOutput s u a z l r w act sites spent ∧
      k + archiveReserve sites ≤ siteReserve z + C_slice*spent + branchFee act + 54 := by
  by_cases walk : ∃ b, act = .walk b
  · obtain ⟨b,rfl⟩ := walk
    have size := pop.size
    cases input with
    | @walk _ n f x pre xs ks vs hd cursor target tail live first rep part phi cut len rest count
        c phy pool es events τ S T G e neighbor rows issue geom =>
      obtain ⟨t,a,k,y,i,j,m,h,go,built,result,emitted,short,keep,pay,addr⟩ :=
        Walk.produce_runs rows issue pop.ptr hd cursor target tail live first rep part phi cut len rest count
      have hit : (boundary y b).matches τ b (.equality e) := by
        rw [result.changed]
        exact ⟨rfl,geom.vertex,c.line,rfl,geom.edge,geom.meet⟩
      exact ⟨a,_,_,_,go.mono le_rfl (by simp [forwardSpace,extraSpace];omega),
        .hit (.walk result geom hit short keep emitted.clear) result addr emitted built,
        by simp [archiveReserve,branchFee];omega⟩
    | reversed miss data =>
      obtain ⟨t,k,go,hp,bank,head,fee⟩ := Walk.miss_runs pop.ptr miss data (withFragment b)
      exact ⟨t,k,_,_,go.mono le_rfl (by omega),
        .miss miss data (.reversed miss data hp bank head),by simp [archiveReserve,branchFee];omega⟩
  obtain ⟨t,k,ys,m,go,out,pay⟩ := branch_runs pop input
  have eq : forwardBranch act = branch act := by
    cases act with
    | walk b => exact (walk ⟨b,rfl⟩).elim
    | _ => rfl
  rw [eq]
  exact ⟨t,k,ys,m,go.mono le_rfl (by unfold forwardSpace;omega),
    .ordinary out (fun b eq => walk ⟨b,eq⟩),by omega⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase.Phase

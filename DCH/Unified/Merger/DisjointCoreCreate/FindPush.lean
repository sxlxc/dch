module
public import DCH.Unified.Merger.DisjointCoreCreate.FindRead
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open Bridge
namespace Find

def outward := loop 9 8 push
def restart : Micro := .copy 6 9

variable {x : Data} {q u y : Loc} {s : Mem} {d : Bool} {n : ℕ}

theorem outward_runs (ls : ∀ b, Lane x s.heap b) (at_ : At s u q) (qmem : q ∈ x.all)
    (mem : u ∈ x.lane d) (act : Advance (x.lane d) q u y n) :
    ∃ t, Run outward s t ((pushRate+2)*(n+1)+1) s.size ∧ t.heap = s.heap ∧
      t.reg 6 = .ptr y.addr ∧ t.reg 7 = .ptr q.addr ∧ t.reg 8 = .nil ∧
      t.reg 14 = value .gt ∧ t.reg 15 = value .lt := by
  induction act generalizing s with
  | @stop u term =>
    obtain ⟨w,lk⟩ := nextRead (ls d) mem
    have skip : ¬(cmp q.point u.point = .gt ∧ w 1 ≠ .nil) := by
      rintro ⟨a,b⟩
      obtain ⟨_,rd,z⟩ := endRead (ls d) (term.resolve_left (not_not.mpr a))
      rw [lk,Option.some.injEq] at rd
      exact b (rd.symm ▸ z)
    obtain ⟨t,go,h,l,v,k,j,p,m⟩ := forward_run at_ (read ls (inAll mem)) (read ls qmem) lk
    rw [ite_eq_right skip] at l v
    have sz : t.size = s.size := by rw [Store.size,h];rfl
    have halt : t.reg 9 = t.reg 8 := v.trans (j.trans at_.nil).symm
    have live : s.reg 9 ≠ s.reg 8 := by rw [at_.nil];exact at_.more
    exact ⟨t,(more live go (done halt)).mono (by omega) (by omega),
      h,l,k.trans at_.second,j.trans at_.nil,p.trans at_.pos,m.trans at_.neg⟩
  | @move u w y n next_ check _ ih =>
    obtain ⟨r,lk,a⟩ := (Back.link (ls d) next_).1
    obtain ⟨t,go,h,l,v,k,j,p,m⟩ := forward_run at_ (read ls (inAll mem)) (read ls qmem) lk
    simp only [check,a,ne_eq,reduceCtorEq,not_false_eq_true,and_self,ite_true] at l v
    have sz : t.size = s.size := by rw [Store.size,h];rfl
    have new_ : At t w q := ⟨l,k.trans at_.second,j.trans at_.nil,
      by rw [v];exact at_.more,p.trans at_.pos,m.trans at_.neg⟩
    obtain ⟨z,run,hp,out⟩ := ih (by rw [h];exact ls) new_ next_.mem.2
    have live : s.reg 9 ≠ s.reg 8 := by rw [at_.nil];exact at_.more
    exact ⟨z,(more live go run).mono (by rw [Nat.mul_add _ (n+1),Nat.mul_one];omega)
      (by omega),hp.trans h,out⟩

end Find
end DCH.Unified.Merger.DisjointCoreCreate

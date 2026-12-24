module

public import DCH.Machine.HeapFrameStep
import Mathlib.Tactic

/-! Existing local records may be interleaved with caller records. At
allocation, extend the address correspondence while fixing all live
local names. The liveness premise excludes observing an allocator's
choice of a previously released address through a stale pointer. -/
@[expose] public section
noncomputable section
namespace DCH.PointerMachine.HeapFrame
open scoped Classical

variable {M : PointerMachine} {frame : Rows M.fields} {f : Names} {s t : M.State}

/-- Names visible to instructions, including data in inactive local rows. -/
inductive Mentioned (s : M.State) (a : ℕ) : Prop where
  | register (i) : s.reg i=.ptr a → Mentioned s a
  | field (i r j) : s.heap.lookup i=some r → r j=.ptr a → Mentioned s a

/-- A sufficient, allocator-independent condition for interleaved arenas. -/
def ClosedAtAlloc (s : M.State) :=
  ∀ dst next,M.code s.pc=.alloc dst next → ∀ a,Mentioned s a → a∈s.heap.keys

def extend (f : Names) (a b : ℕ) : Names := f.trans (Equiv.swap (f a) b).toEmbedding

theorem extend_new (f : Names) (a b : ℕ) : extend f a b a=b := Equiv.swap_apply_left _ _

theorem extend_same (f : Names) {a b i : ℕ} (n : i≠a) (v : f i≠b) : extend f a b i=f i :=
  Equiv.swap_apply_of_ne_of_ne (f.injective.ne n) v

private theorem word_fixed {f g : Names} (w : Word) (eq : ∀i,w=.ptr i → f i=g i) : word f w=word g w := by
  cases w <;> first | rfl | exact congrArg Word.ptr (eq _ rfl)

theorem StateRep.relabel (state : StateRep f frame s t) (g : Names)
    (live : ∀a∈s.heap.keys,g a=f a) (use : ∀a,Mentioned s a → g a=f a) : StateRep g frame s t := by
  constructor
  · exact state.pc
  · rw [state.registers];funext i;exact word_fixed _ (fun a h => (use a (.register i h)).symm)
  · constructor
    · rw [state.heap.keys,Finset.image_congr live]
    · intro a ha;rw [live _ ha];exact state.heap.separate _ ha
    · intro a r lk;rw [live _ (Finmap.mem_of_lookup_eq_some lk),state.heap.localRow _ _ lk]
      congr 1;funext j;exact word_fixed _ (fun i h => (use i (.field a r j lk h)).symm)
    · exact state.heap.callerRow

theorem StateRep.toHeap (state : StateRep f frame s t) : atHeap f s t.heap=t := by
  rcases s with ⟨sp,sr,sh⟩;rcases t with ⟨tp,tr,th⟩
  have pc : tp=sp := state.pc
  have regs : tr=row f sr := state.registers
  subst tp tr;rfl

/-- Single-step extension in an interleaved heap. Aliases of all source
records, including records released by this step, are fixed by the extension. -/
theorem interleave {q : M.State} (state : StateRep f frame s t) (exec : M.step s=some q) (safe : ClosedAtAlloc s) :
    ∃ g u,M.step t=some u ∧ StateRep g frame q u ∧ ∀i∈s.heap.keys,g i=f i := by
  have apply_ (g : Names) (now : StateRep g frame s t) (compat : Compatible g s t) (ag : ∀i∈s.heap.keys,g i=f i) : ∃ g u,M.step t=some u ∧ StateRep g frame q u ∧ ∀i∈s.heap.keys,g i=f i := by
    obtain ⟨h,next,post⟩ := one exec now.heap (now.toHeap ▸ compat)
    rw [now.toHeap] at next
    exact ⟨g,atHeap g q h,next,⟨rfl,rfl,post⟩,ag⟩
  by_cases allocation : ∃dst next,M.code s.pc=.alloc dst next
  · obtain ⟨dst,next,op⟩ := allocation
    let g := extend f s.fresh t.fresh
    have agree {i : ℕ} (hi : i∈s.heap.keys) : g i=f i := extend_same f (fun eq => fresh_not_mem s (eq ▸ hi))
      (fun eq => fresh_not_mem t (eq ▸ state.heap.member hi))
    exact apply_ g (state.relabel g (fun _ => agree) (fun a h => agree (safe _ _ op a h))) (fun _ _ _ => extend_new ..) (fun _ => agree)
  · exact apply_ f state (fun dst next eq => False.elim (allocation ⟨dst,next,eq⟩)) (fun _ _ => rfl)

end DCH.PointerMachine.HeapFrame

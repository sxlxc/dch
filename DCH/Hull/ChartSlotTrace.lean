module

public import DCH.Hull.ChartSlotSim
import Mathlib.Tactic

/-! Full trace simulation. The time multiplier is seven and the
increase over the caller's initial peak is twice the increase in
the native heap. All surviving lower addresses are unchanged. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame FingerTree.Code.Flow
open scoped Classical

variable {R : ℕ}

variable {P : Code R} {m k frame : Rows 6} {H K : Rows 9} {mate : ℕ → ℕ}
  {s t : Host R} {a b : P.machine.State} {f : Names} {n p : ℕ}

theorem simulate_trace (grow : RecordFields.Growing P) (walk : Trace P.machine a b n p)
    (state : Sim P a s m frame f H mate) :
    ∃t k g K next,Run P a.pc b.pc s t (7*n) t.size ∧ Sim P b t k frame g K next ∧
      Progress P a b s t m k f g ∧ Kept H m mate K k next := by
  induction walk generalizing s m f H mate with
  | refl a => exact ⟨s,m,f,H,mate,.refl _,state,⟨Finset.Subset.refl _,Finset.Subset.refl _,fun _ _ => rfl,rfl⟩,Kept.refl ..⟩
  | @step a b c time peak step _ ih =>
    obtain ⟨u,w,h,J,l,run,mid,first,a_⟩ := simulate_step state step (grow a.pc)
    obtain ⟨t,k,g,K,next,rest,done_,last,b_⟩ := ih mid
    have sz := last.delta
    have sub := Finset.card_le_card last.in_use
    refine ⟨t,k,g,K,next,(run.then_ rest).weaken (by omega) (by omega),done_,
      ⟨first.in_use.trans last.in_use,first.allocated.trans last.allocated,?_,?_⟩,a_.trans b_⟩
    · exact fun i hi => (last.old i (first.in_use hi)).trans (first.old i hi)
    · have := first.delta;omega
  | weaken _ ht hp ih =>
    obtain ⟨t,k,g,K,next,run,done_,pr,keep⟩ := ih state
    exact ⟨t,k,g,K,next,run.weaken (Nat.mul_le_mul_left _ ht) le_rfl,done_,pr,keep⟩

theorem Closed.rename (c : Closed H) (emb : Embeds f ∅ H K) : Closed K := by
  intro i r rd j
  have mem : i∈K.keys := Finmap.mem_of_lookup_eq_some rd
  rw [emb.keys] at mem
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ((Finset.mem_union.mp mem).resolve_left (by simp))
  obtain ⟨row,hit⟩ := Finmap.mem_iff.mp ha
  rw [emb.localRow _ _ hit] at rd
  cases Option.some.inj rd
  intro b eq
  cases e : row j <;> simp [word,e] at eq
  subst b;exact emb.member (c _ _ hit j _ e)

theorem identity (H : Rows 9) : Embeds (Function.Embedding.refl ℕ) ∅ H H := by
  constructor
  · ext;simp
  · simp
  · intro i r rd
    have equal : HeapFrame.row (Function.Embedding.refl ℕ) r=r := by
      funext j;rw [row_apply];cases r j <;> rfl
    rw [equal];exact rd
  · simp

structure Receipt (a b : Raw R) (s t : Host R) (m k frame : Rows 6) (f : Names)
    (K : Rows 9) (next mate : ℕ → ℕ) : Prop where
  image : Embeds f ∅ b.heap K
  heap : View K (HeapFrame.row f b.reg) t k frame next
  closed : Closed K
  held : ∀i∈a.heap.keys,f i=i
  old : m.keys⊆k.keys
  size : t.size+2*a.size=s.size+2*b.size
  retains : Kept a.heap m mate K k next

theorem translated (grow : RecordFields.Growing P) {a b : Raw R} (walk : P.Runs a b n p)
    (live : Opened a.heap a.reg) (start : View a.heap a.reg s m frame mate) :
    ∃t k g K next,(program P).Runs s t (7*n) (s.size+2*(p-a.size)) ∧
      Receipt a b s t m k frame g K next mate := by
  have size := walk.output_size
  obtain ⟨j,stopped,run⟩ := walk
  have initial : Sim P (P.state P.first a) s m frame (Function.Embedding.refl ℕ) a.heap mate := by
    refine ⟨live,identity _,?_⟩
    have row : HeapFrame.row (Function.Embedding.refl ℕ) a.reg=a.reg := by
      funext i;rw [row_apply];cases a.reg i <;> rfl
    rw [show (P.state P.first a).reg=a.reg from rfl,row];exact start
  obtain ⟨u,w,g,J,l,go,finish,pr,keep⟩ := simulate_trace grow run initial
  have delta : u.size+2*a.size=s.size+2*b.size := pr.delta
  refine ⟨u,w,g,J,l,⟨entry P j,?_,go.weaken le_rfl (by omega)⟩,finish.names,finish.fields,
    finish.live.1.rename finish.names,pr.old,pr.allocated,delta,keep⟩
  simp [entry,instr,stopped];rfl

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift

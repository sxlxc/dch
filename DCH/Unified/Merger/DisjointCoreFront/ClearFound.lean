module
public import DCH.Unified.Merger.DisjointCoreFront.FindBoth
public import DCH.Unified.Merger.DisjointCoreFront.Sweep
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront.Guard
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete DisjointCore
open TieBookWrapper (Heap Split)
open InitLane (Wide)
open FingerTree24Mut (Step)
open scoped Classical

def load (src : Fin 35) : Step 35 10 := .seq (.copy src 0) (.clear 8)

def clearFound (src : Fin 35) : Routine 35 10 :=
  .seq 8 ((load src).toRoutine 8) (ifEq 0 8 (.skip _ _) clearOwner)

variable {x y : Data} {r j : ℕ} {h f : Heap} {v : Loc} {b d : Bool}
  {s : Wide} {I : Inputs} {H : Finset Point} {u : Point → ℕ} {w : Word}

theorem transfer {zs : List SiteData} (step : Sweep x y zs)
    (entry : Recorded x b j v d w) : Recorded y b j v d w := by
  have same := congrArg Data.both step.same
  change y.both = x.both at same
  rcases entry with hit|⟨nil,no⟩
  · left;unfold found;rw [same];exact hit
  exact .inr ⟨nil,fun i e => no i (step.sub _ _ _ _ e)⟩

theorem clearFound_runs (g : Graph x r h) (l : Logical x I H u) (part : Split s.heap h f)
    (idx : (x.lane b)[j]? = some v) (src : Fin 35) (entry : Recorded x b j v d (s.reg src)) :
    ∃ t k y zs, (clearFound src).Runs s t 16 s.size ∧ t.reg 1 = s.reg 1 ∧
      bank t = bank s ∧ Split t.heap k f ∧ k.keys = h.keys ∧ Graph y r k ∧ Logical y I H u ∧
      Sweep x y zs ∧ ∀ i, y.jump b i d ≠ some j := by
  let a := (s.put 0 (s.reg src)).put 8 .nil
  have first : ((load src).toRoutine 8).Runs s a 3 s.size := (Step.sound _ _ rfl).1
  have keep : bank a = bank s := by funext i;fin_cases i <;> rfl
  have sz : a.size = s.size := rfl
  rcases entry with ⟨z,m,ptr,o,n,dst⟩|⟨nil,no⟩
  · have ne : a.reg 0 ≠ a.reg 8 := by change s.reg src ≠ .nil;simp [ptr]
    change z.owner = some o at n
    obtain ⟨t,k,i,j',run,_,one,save,sp,keys,graph,logic,done_⟩ :=
      clearOwner_runs (s:=a) g l part m n ptr
    obtain ⟨c,q⟩ : ∃ c, z ∈ x.archive c := by
      rcases List.mem_append.mp m with e|e
      · exact ⟨false,e⟩
      exact ⟨true,e⟩
    obtain ⟨i',hi,eq⟩ := List.mem_iff_getElem.mp q
    have row := ((g.resident c).rows i' hi).2.2.2.2
    rw [eq] at row
    obtain ⟨_,left,right,_⟩ := row o n
    have mem : o.dst d ∈ x.all := by cases d <;> assumption
    have nd := (List.nodup_cons.mp g.unique).2
    have simple := (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp nd).1).1).2.1
    have same := List.inj_on_of_nodup_map simple mem (inAll (List.mem_of_getElem? idx)) dst
    refine ⟨t,k,_,[z],(Routine.seq_runs 8 first (ifEq_false ne run)).mono le_rfl
      (by simp [sz]),one,save.trans keep,sp,keys,graph,logic,⟨rfl,
        fun _ _ _ _ hit => cutSource_subset (cutSource_subset hit),by simpa [n] using done_⟩,?_⟩
    intro p hit
    exact (done_ _ _ _ _ hit).2 (by rw [same];exact idx)
  have test : a.reg 0 = a.reg 8 := nil
  exact ⟨a,h,x,[],(Routine.seq_runs 8 first (ifEq_true test (Routine.skip_runs a))).mono
    (by decide) (by simp [sz]),rfl,keep,part,rfl,g,l,⟨rfl,fun _ _ _ _ hit => hit,by simp⟩,no⟩

end DCH.Unified.Merger.DisjointCoreFront.Guard

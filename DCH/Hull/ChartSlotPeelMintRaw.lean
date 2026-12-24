module

public import DCH.Hull.ChartSlotPeelMint
import Mathlib.Tactic

/-! The singleton primitive includes one explicit nil assignment and one base write. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
open PointerMachine HeapFrame Parametric Kinetic
open Outer (Block)
open JoinDelete.Physical
open Merger.Physical (Cell head Extends Base)
open Merger.Physical.SourceSplice (Thread Extends.read Chain.hasPayload)
open Merger.Physical.SharedHandle.Retained (read_live)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Fragment Program)
open Lift (Kept)
open Upward (roundPacket Shipment prepaid)
open Cleanup (Bill Issued History)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K : Rows 9} {i j node n : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {ranks : Finset ℕ}
  {A B X Y P Q R : List Cell} {S T L : Finset Point} {p : Point} {x y z : Cell}
  {s t u : Machine} {m k frame : Rows 6} {mate next : ℕ → ℕ}

variable {xs : List (Finset Point)} {work : ℕ}

open Prepare Prepare.Operand.Index
open JoinDelete.Physical.JoinFork (extends_mem)
open Merger.Physical.SharedHandle.Creation (lookup_of_fields)
variable {G : Rows 9} {pool : Finset ℕ} {child leaf root : ℕ}
  {q : Wire.Mounted H J d S T A B i j child leaf root}

open JoinDelete.Physical.ExtractorGate.Paper.Refresh
open Merger.Physical.SourceSplice (Links nextAt build_chain chain_fields)
open PointerMachine.RecordFields
variable {a b c : ExtractorMove.Mem} {owner : ℕ}
open JoinDelete.Physical.ExtractorGate.Routed (Site)

open JoinLevel (allocated alloc alloc_runs)

open LocatorStack (Stack)
variable {bs : List Bill} {slots : Point → List ℕ}

open Merger.Physical.PaperReplace.Direct.Junction.Gaps
open JoinDelete.Physical.ExtractorGate.Routed.Site (leafPoints added)
variable {prior : Point → List ℕ}

open Lift (moved renamed_read)
variable {g : Names}
open SingletonEdit (small)

open LocatorStack (BatchFrame region)
open JoinDelete.Physical.ExtractorGate.Routed (Site)
variable {first second : Site} {U : Finset Point}

open Lift (Host Raw Start)
variable {z z' : Lift.Host 24} {base slot : ℕ}
namespace Mint

variable {src dst : Lift.Raw 24}

def cleared (src : Lift.Raw 24) (base : ℕ) (v : Fin 9 → Word) : Lift.Raw 24 :=
  ⟨Function.update src.reg 6 .nil,src.heap.insert base (Function.update (Function.update v 5 .nil) 4 .nil)⟩

theorem change (src : Lift.Raw 24) (rd : src.heap.lookup base=some v)
    (coord : Base src.heap ⟨0,base,p⟩) : Meta src.heap (cleared src base v).heap := by
  have hz : base∈src.heap.keys := Finmap.mem_of_lookup_eq_some rd
  refine ⟨by simp [cleared,FingerTree.Code.insertKeys,hz],?_,?_⟩
  · intro y old
    obtain ⟨r,hit,a,b⟩ := old
    by_cases eq : y.base=base
    · rw [eq,rd] at hit
      subst base
      cases Option.some.inj hit
      exact ⟨_,Finmap.lookup_insert _,a,b⟩
    exact ⟨_,(Finmap.lookup_insert_of_ne _ eq).trans hit,a,b⟩
  intro i _ off
  have diff : i≠base := by rintro rfl;exact off _ rfl coord
  exact Finmap.lookup_insert_of_ne _ diff

theorem raw (hs : Merger.Spec op rep φ C) (d : JoinDelete.Physical.Directory)
    (src : Lift.Raw 24) (x : src.reg 0=.scalar p.1) (y : src.reg 1=.scalar p.2)
    (old : ranks⊆src.heap.keys) (closed : Lift.Closed src.heap) :
    ∃t node base slot,program.Runs src t 40 (src.size+3) ∧
      Extends src.heap t.heap ∧ base∉src.heap.keys ∧

      Tree hs ranks (withLeaf d p node base slot) t.heap
        ((BlockState.primary hs).singleton p).ret node [⟨slot,base,p⟩] ∧
      t.reg 22=.ptr node ∧ t.reg 3=.ptr base ∧ t.reg 4=.ptr slot ∧
      (∀i,Lift.RankPorts i → t.reg i=src.reg i) := by
  obtain ⟨t,node,base,slot,run,data_,more,fresh,root,addr,shell,held⟩ :=
    Lift.make_leaf_runs src p x y
  let post := cleared t base (Singleton.baseRecord p node base slot)
  have step : clean.exec t=some post := by
    simp [post,cleared,clean,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,addr,data_.point]
  have changed : Meta t.heap post.heap :=
    change t data_.point (p:=p) ⟨_,data_.point,rfl,rfl⟩
  have old_ := initial hs d data_ old more closed fresh
  have final_ := changed.tree old_
  refine ⟨post,node,base,slot,(Routine.seq_runs 0 run (clean.sound 0 step).1).mono
    (by decide) (max_le le_rfl run.output_size),?_,fresh,⟨final_,?_⟩,root,addr,shell,?_⟩
  · intro i v rd
    have ne : i≠base := fun eq => fresh (eq ▸ Finmap.mem_of_lookup_eq_some rd)
    exact (Finmap.lookup_insert_of_ne _ ne).trans (more _ _ rd)
  · intro q hq
    rw [show ((BlockState.primary hs).singleton p).ret.lines={p} from
      (BlockState.primary hs).leaf_set p] at hq
    cases Finset.mem_singleton.mp hq
    rw [show (withLeaf d p node base slot).base p=base from Function.update_self ..]
    rintro f (rfl|rfl|rfl) <;> simp [post,cleared,FingerTree.Code.read,Singleton.baseRecord,baseRow,JoinDelete.Physical.flag]
  intro i hi
  have ne : i≠6 := by intro h;subst i;exact (by unfold Lift.RankPorts at hi;contradiction)
  exact (Function.update_of_ne ne ..).trans (held _ hi)

end Mint

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling

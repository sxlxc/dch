module

public import DCH.Hull.ChartSlotPeelMintRaw
import Mathlib.Tactic

/-! Create a singleton with a reserved routed stack on the actual packed chart heap. -/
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

theorem Tree.rename (tree : Tree hs ranks d H l node X)
    (image : Embeds g ∅ H K) (held : ∀i∈ranks,g i=i) :
    Tree hs ranks (Lift.directory g d) K l (g node) (X.map (Lift.moved g)) :=
  ⟨tree.family.rename image held,fun p h _ hf => Lift.renamed_read image (tree.empty p h _ hf)⟩

theorem packed (hs : Merger.Spec op rep φ C) (d : JoinDelete.Physical.Directory)
    (x : z.reg 0=.scalar p.1) (y : z.reg 1=.scalar p.2)
    (old : ranks⊆H.keys) (initial : Lift.Start z m frame H mate) :
    ∃u k K next node base slot,(Lift.compile program).Runs z u 280 (z.size+6) ∧
      Lift.Start u k frame K next ∧ Kept H m mate K k next ∧ Extends H K ∧
      base∉H.keys ∧
      Tree hs ranks (withLeaf d p node base slot) K
        ((BlockState.primary hs).singleton p).ret node [⟨slot,base,p⟩] ∧
      u.reg 22=.ptr node ∧ u.reg 3=.ptr base ∧ u.reg 4=.ptr slot ∧
      (∀i,Lift.RankPorts i → u.reg (Lift.reg i)=z.reg (Lift.reg i)) := by
  obtain ⟨t,node,base,slot,run,ext,fresh,data_,root,addr,shell,held⟩ :=
    raw hs d (Lift.window z H) x y old initial.ready.1
  rw [← Lift.defer_eq growing] at run
  obtain ⟨u,k,g,K,next,go,finish,ex,rec_⟩ := Lift.dispatch initial run ext

  have lifted := data_.rename rec_.image (fun _ h => rec_.held _ (old h))
  refine ⟨u,k,K,next,g node,g base,g slot,go,finish,rec_.retains,ex,?_,?_,?_,?_,?_,?_⟩
  · exact fun hit => fresh (g.injective (rec_.held _ hit) ▸ hit)
  · apply lifted.change
    intro q hq
    rw [show ((BlockState.primary hs).singleton p).ret.lines={p} from
      (BlockState.primary hs).leaf_set p] at hq
    cases Finset.mem_singleton.mp hq
    rw [show (withLeaf d p (g node) (g base) (g slot)).base p=g base from Function.update_self ..]
    change g base=g ((withLeaf d p node base slot).base p)
    rw [show (withLeaf d p node base slot).base p=base from Function.update_self ..]
  · exact (rec_.heap.ports 22).trans (congrArg (word g) root)
  · exact (rec_.heap.ports 3).trans (congrArg (word g) addr)
  · exact (rec_.heap.ports 4).trans (congrArg (word g) shell)
  intro i hi
  rw [rec_.heap.ports i,row_apply,held i hi]
  exact Lift.live_fixed (initial.ready.2 i) rec_.held

end Mint

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling

module

public import DCH.Hull.ChartGroupNativeProject
import Mathlib.Tactic

/-! Each invocation can start directly on the extended heap left by
the previous one. The projection is used only in the proof. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical


open Slot.Primary (Root Present)
open Merger.Physical (Extends)
open JoinDelete.Physical.JoinFork (twoLevels)
open Outer (Block)
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J L : Rows 9} {a b i : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {x y root : Cell} {xs ys zs : List Cell} {l r out : Block rep} {bs : List (Block rep)}

variable {m k : Rows 6} {e : RecordFields.Extra 3}
  {s : Group.Mem} {p : Slot.Payload}

open Kinetic.Tournament
variable {h j : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}

def narrow (s : Work) : Group.Wide := ⟨(Store.base (R:=13) (K:=7) s).reg,project s.heap⟩
def tailRegs (s : Work) := Store.extra (R:=13) (K:=7) s

theorem recover_work (s : Work) : lift (narrow s) (extra s.heap) (tailRegs s)=s := by
  have eq : RecordFields.store (extra s.heap) (narrow s)=Store.base (R:=13) (K:=7) s := by
    change (⟨_,RecordFields.heap (extra s.heap) (project s.heap)⟩ : PointerMachine.Store 13 9)=_
    rw [recover];rfl
  rw [lift,eq,tailRegs,Store.extend_base]

theorem project_visit (step : Visit hs m tab cache j a ids seed event rs) (old : Over m H) :
    Visit hs (project H) tab cache j a ids seed event rs ∧
    ∀r∈rs,content (project H) tab r=content m tab r := by
  obtain ⟨⟨row,rd,data⟩,chain,inputs,full,valid⟩ := step
  have eq (i) (hi : i∈rs.map tab.addr) : (project H).lookup i=m.lookup i := by
    obtain ⟨_,hit⟩ := chain.lookup hi
    exact old _ (Finmap.mem_of_lookup_eq_some hit)
  refine ⟨⟨⟨row,(old _ (Finmap.mem_of_lookup_eq_some rd)).trans rd,data⟩,chain.mono eq,
    inputs,full,valid⟩,?_⟩
  intro r hr
  unfold content
  rw [eq _ (List.mem_map.mpr ⟨_,hr,rfl⟩)]

def input (s : Work) := payload (narrow s).base

theorem on_heap (hs : Merger.Spec op rep φ C) (s : Work)
    (step : Visit hs m tab cache j a ids seed event rs) (old : Over m s.heap)
    (ptr : s.reg 12=.ptr a) (source : Live d s.heap (input s) seed)
    (entries : ∀r∈rs,Live d s.heap (content m tab r) (cache.get r)) :
    let cost := (group (BlockState.primary hs) event.inputs).time
    ∃t,build.Runs s t (210*cost) (s.size+2*2^j+3*cost) ∧ Extends s.heap t.heap ∧
      Present event.output ∧ Nonempty (Root d t.heap event.output.lines (t.reg 13)) := by
  obtain ⟨visit_,same⟩ := project_visit step old
  have call := build_runs (d:=d) hs (narrow s) (tailRegs s) (support s.heap) visit_ ptr ∅
    (by simp [narrow])
  have eq : RecordFields.heap (extra s.heap) (narrow s).heap=s.heap := recover _
  have size : (narrow s).size=s.size := congrArg Finset.card (project_keys _)
  rw [eq,recover_work,size] at call
  refine call source ?_
  intro r hr
  rw [same _ hr];exact entries r hr

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native

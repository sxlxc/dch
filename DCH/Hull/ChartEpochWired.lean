module

public import DCH.Hull.ChartEpochEmission
public import DCH.Hull.ChartTicketUpdate
import Mathlib.Tactic

/-! Wire the actual registry operations to the primary and command
dispatcher at either bootstrap level. The detailed registry proofs
preserve the old primary and query rows outside the edited region. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}

theorem Primary.front (ok : P.Primary X mono) : Front X mono P.compiler where
  initial := ⟨null_wiring hs hp.toVerticalHeap P.wiring,ok.initial⟩
  empty := fun {j} big => ⟨level_wiring hs hp.toVerticalHeap P.wiring (j+1),ok.empty big⟩
  size := fun big fit ready => (ok.size big fit ready).trans (P.allotted _)
  add := by
    intro j a cr s own frame eq apart ready p big room fresh arg
    obtain ⟨v,addr,d,entry⟩ := Current.registry (P:=P) ready
    obtain ⟨t,k,run,heap,away,registry,regs,held,output⟩ :=
      P.wiring.add_detail s eq apart entry p big room fresh arg
    exact ok.prefix_runs eq apart ready arg big (Nat.le_trans (Nat.le_succ _) room)
      (add_scan a p big room fresh)
      ⟨t,k,run,heap,away,registry,regs,⟨v,addr,d,entry,held⟩,output⟩
      (fun delivered => ok.add p big room fresh delivered)
  erase := by
    intro j a cr s own frame eq apart ready fit p big live arg
    obtain ⟨v,addr,d,entry⟩ := Current.registry (P:=P) ready
    obtain ⟨t,k,run,heap,away,registry,regs,_,held,output⟩ :=
      P.wiring.erase_detail s eq apart entry p big live arg
    exact ok.prefix_runs eq apart ready arg big fit.le (erase_scan a p big live)
      ⟨t,k,run.mono le_rfl (Nat.le_add_right ..),heap,away,registry,regs,
        ⟨v,addr,d,entry,fun i _ _ miss => held i miss⟩,output⟩
      (fun delivered => ok.erase p big live fit delivered)

theorem points (ok : P.Primary X mono) (actions : Actions X mono P.compiler P.driver) :
    Points (updates hs hp mono) (layer hs X) (P.compiler.selected P.driver).target :=
  Journal.points (ok.front.selected _) actions.publisher

theorem first {Q : Controller hs baseHeap K}
    (ok : Q.Primary mutableBase base_mono)
    (actions : Actions mutableBase base_mono Q.compiler Q.driver) :
    Fixed (inner hs).toEpochUpdates (layer hs mutableBase)
      ((Q.compiler.selected Q.driver).program base_mono).assembled :=
  innerFixed (ok.front.selected _) actions.publisher

def second {Q : Controller hs ((inner hs).heap base_mono) K}
    (ok : Q.Primary (firstIndex hs) (boost_mono base_mono))
    (actions : Actions (firstIndex hs) (boost_mono base_mono) Q.compiler Q.driver) :
    PointEdits hs K := ⟨_,points ok actions⟩

def editor {Q : Controller hs ((inner hs).heap base_mono) K}
    (ok : Q.Primary (firstIndex hs) (boost_mono base_mono))
    (actions : Actions (firstIndex hs) (boost_mono base_mono) Q.compiler Q.driver) :
    Editor (optimal hs) (K+8) := pointEditor hs (second ok actions)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller

module

public import DCH.Hull.ChartSlotGroveTagged
public import DCH.Hull.ChartSlotTaggedEntry
import Mathlib.Tactic

/-! The complete tagged insertion returns all recursive merger caches for the next deletion. It retains the original routed-slot, tagged-coordinate and safe-publication conclusions. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open Lift
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Outer (Block)
open Kinetic.Tournament
open Arena (front)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {m w frame : Rows 6} {h j a : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}
  {H : Rows 9} {mate : ℕ → ℕ} {events : List (Outer.Birth rep)} {js : List ℕ}
  {out : Block rep}


open Outer Catalog
variable {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D} {db : Slot.Table (epochHeight j)}

open Buckets (Config)
variable {c : Config}

set_option maxRecDepth 4096 in
theorem packed_entry_fresh (v : Tagged hs hp j) (p : Point) (big room fresh_)
    (prior : Cover v d db m H)
    (s : Panel) (wait : Waiting v d db ids (handles (panel s)) m w H mate)
    (eq : s.heap=w ∪ frame) (dis : w.Disjoint frame)
    (cards : ∀q∈v.data.live,Paired c H w mate d q)
    (x : s.reg 0=.scalar p.1) (y : s.reg 1=.scalar p.2)
    (arg : s.reg 32=exponent c p) (handle : s.reg 33=incidence c p)
    (active : c.line (c.tag p)) :
    let b := (v.add p big room fresh_).ret
    let price := (Journal.emitAdd v p big room fresh_).primary
    let es := (v.data.frame.add p big room fresh_).data.primary.births
    ∃t k z K next d' e js,
      taggedEntry.Runs s t (2121*(j+1)+79828*price+703) (s.size+328*price+13) ∧
      Occupied b d' e js (panel t) k z frame K next ∧ Spared H w mate K z next ∧
      Routed v b db e m k H K (t.reg 8) ∧ Group.Native.Commands d' K (t.reg 19) (added p es) ∧
      db.Extends e ∧ d'.base p∉H ∧ (∀q∈v.data.live,d'.base q=d.base q) ∧
      Cover b d' e k K ∧ (∀q∈b.data.live,Paired c K z next d' q) ∧
      ∀change∈Group.Native.added p es,Group.Writer.Safe b.data.live change ∧
        (∀q∈change.1,Group.Writer.TaggedBase c z d' q) ∧
        (∀q∈change.2,Group.Writer.TaggedBase c z d' q) := by
  let start : Host 24 := Store.base (K:=9) s
  obtain ⟨u,run,ok,xx,yy⟩ := wake_runs start wait eq dis p x y
  let a : Panel := u.extend (Store.extra (R:=26) (K:=9) s)
  have back : panel a=u := by
    have same : (panel a).reg=u.reg := by funext i;fin_cases i <;> rfl
    exact congrArg (fun regs => (⟨regs,u.heap⟩ : Host 24)) same
  have first : Occupied v d db ids (panel a) m w frame H mate := back.symm ▸ ok
  obtain ⟨t,k,z,K,next,d',e,js,go,finish,spared,picked,commands,more,fresh,covered,one,old⟩ :=
    Grove.packed_tagged_fresh v p big room fresh_ prior a first xx yy arg handle active
  have bank := wake.bank_runs (Store.extra (R:=26) (K:=9) s) run
  unfold start at bank
  rw [Store.extend_base] at bank
  have both := Routine.seq_runs 0 bank go
  have keep (q) (hq : q∈v.data.live) := old c q (fun same => fresh_ (same ▸ hq)) (cards q hq)
  have all_ : ∀q∈(v.add p big room fresh_).ret.data.live,Paired c K z next d' q := by
    intro q hq
    have cells : (v.add p big room fresh_).ret.data.live=Insert.insert p v.data.live :=
      (v.data.frame.add p big room fresh_).geometry
    rw [cells] at hq
    rcases Finset.mem_insert.mp hq with rfl|mem
    · exact one
    · exact (keep q mem).2
  refine ⟨t,k,z,K,next,d',e,js,both.mono (by omega) ?_,finish,spared,picked,commands,more,fresh,
    fun q hq => (keep q hq).1,covered,all_,?_⟩
  · have size := run.output_size
    change a.size≤s.size at size
    change max s.size (a.size+_+_)≤_
    omega
  · intro change mem
    have safe := added_safe v p big room fresh_ ok.state change mem
    exact ⟨safe,fun q hq => (all_ q (safe.old q hq)).tagged,
      fun q hq => (all_ q (safe.new_ q hq)).tagged⟩



end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove

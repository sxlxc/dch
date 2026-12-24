module

public import DCH.Hull.ChartSlotOwnerPublish
public import DCH.Hull.ChartSlotPublishPrimary
import Mathlib.Tactic

/-! Each primary insertion publishes the same packet journal and updates direct slot links for the final chain before entering the dispatcher. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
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

namespace Owner
open IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
variable {c : Config} {p : Point} {v : Tagged hs hp j} {s : Desk}
  {g : Point → ℕ} {book next after : Rows 6} {slot : Word} {ps : List Point}

def publish : Code37 := .seq 0 ensureCuts
  (.seq 0 (taggedEntry.bank 2) (.seq 0 moved publishReports))

variable {r : Option FallbackRow}

set_option maxRecDepth 4096 in
theorem publish_runs (v : Tagged hs hp j) (p : Point) (big room fresh_)
    (s : Desk) (ok : Lift.Layout c v d db ids s m w H mate r)
    (eq : s.heap=w ∪ (book ∪ frame)) (dis : w.Disjoint (book ∪ frame))
    (apart : book.Disjoint frame) (old : Position v db g book)
    (dir : Directory c g book frame (v.add p big room fresh_).ret.data.live)
    (x : s.reg 0=.scalar p.1) (y : s.reg 1=.scalar p.2)
    (arg : s.reg 32=exponent c p) (handle : s.reg 33=incidence c p)
    (active : c.line (c.tag p)) (tag : c.tag=(v.add p big room fresh_).ret.book.tag) :
    let b := (v.add p big room fresh_).ret
    let job := Journal.emitAdd v p big room fresh_
    let row := ensureRow c p r
    ∃t k z K mate' d' e js next,
      publish.Runs s t (2169*(j+1)+80073*job.primary+1463) (s.size+334*job.primary+30) ∧
      Lift.Layout c b d' e js t k z K mate' (some row) ∧
      t.heap=z ∪ (next ∪ frame) ∧ z.Disjoint (next ∪ frame) ∧ next.Disjoint frame ∧
      Spared H w mate K z mate' ∧ db.Extends e ∧ (∀q∈v.data.live,d'.base q=d.base q) ∧
      Writer.Ready c (fixedRows K z mate') row (t.reg 19) job.journal.ret ∧ Position b e g next ∧
      ∃u,u∈b.data.frame.epoch.head.ranks.flatten ∧ Redirect g (chain b u) (.ptr (e.addr u)) book next := by
  obtain ⟨y₀,w₀,start,params,wait,split_,sep,ext₀,ends,fixed,cuts⟩ :=
    ensureCuts_runs (p:=p) s ok.ranks eq dis ok.cuts x y arg
  obtain ⟨a,k,u,K,mate',d',e,js,init_,occ,ext,sel,cmds,grow,base,loc,safe⟩ :=
    packed_entry_kept_selected v p big room fresh_ (entryPanel y₀) wait split_ sep
      (fun q hq => (ok.points q hq).more ext₀)
      (params.x.trans x) (params.y.trans y) (params.arg.trans arg) (params.line.trans handle)
      active
  let b := (v.add p big room fresh_).ret
  let a' : Desk := a.extend (y₀.extra (R:=35) (K:=2))
  have seen : Occupied b d' e js (ports a') k u (book ∪ frame) K mate' := by
    unfold ports
    rw [show entryPanel a'=a from Store.base_extend a _];exact occ
  obtain ⟨_,_,prior⟩ := ok.ranks
  obtain ⟨x',next,walk,final_,free,pos,held,detail⟩ :=
    moved_runs v p big room fresh_ prior.state old grow a' seen apart sel loc dir
  have top : x'.reg 35=y₀.reg 35 := held 35 (by decide)
  have bot : x'.reg 36=y₀.reg 36 := held 36 (by decide)
  have valid : Bookends c (fixedRows K u mate') (ensureRow c p r) x' := cuts.reuse (fixed.kept ext).fixed top bot
  have queue := inbox_fixed occ.start.data.heap cmds loc safe
  rw [← show x'.reg 19=a.reg 19 from held 19 (by decide)] at queue
  obtain ⟨t,z,write,done_,union,apart',more,up,down,result⟩ :=
    publishReports_runs x' big final_ (packed_live occ.start.data.heap) valid queue
  rw [tag,Native.queue_meaning v p big room fresh_] at result
  have bank := taggedEntry.bank_runs (y₀.extra (R:=35) (K:=2)) init_
  unfold entryPanel at bank
  rw [Store.extend_base] at bank
  have full := Routine.seq_runs 0 start (Routine.seq_runs 0 bank (Routine.seq_runs 0 walk write))
  have vol := Writer.queue_volume v p big room fresh_
  dsimp only at vol
  have safe' := ext.more more
  have cap := start.output_size
  have cap' : a'.size≤y₀.size+328*(Journal.emitAdd v p big room fresh_).primary+13 := init_.output_size
  have cap'' := walk.output_size
  refine ⟨t,k,z,K,mate',d',e,js,next,full.mono (by omega) ?_,
    ⟨done_,⟨ends,fixed.kept safe',cuts.change (up.trans top) (down.trans bot)⟩,
      fun q hq => (loc _ hq).more more⟩,union,apart',free,⟨?_⟩,grow,base,result,pos,detail⟩
  · change max _ (max (y₀.size+_+_) (max a'.size (x'.size+_)))≤_
    omega
  · intro i hi off
    obtain ⟨v,rd⟩ := Finmap.mem_iff.mp hi
    have found := ext₀ _ _ rd
    obtain ⟨keep,unused⟩ := safe'.spare _ (Finmap.mem_of_lookup_eq_some found) off
    exact ⟨keep.trans (found.trans rd.symm),unused⟩

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift

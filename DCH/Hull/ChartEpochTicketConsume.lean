module

public import DCH.Hull.ChartEpochTicketDrop
import Mathlib.Tactic

/-! One dispatcher step from the stored command address through fetch, branch and native erase. Covers a missing owner and an owner different from the canonical one. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}

open Slot.Primary.Lift
open Buckets (Config)
open Buckets.Lines (Bench)
variable {W : Epoch.Registry.Wiring K} {a : State hs hp j} {cr : ℕ}
  {s t : Memory K 6} {h frame : Rows 6} {p : Point}


variable {Z : Bank P.wiring} {m : Store K 6}


open Buckets.Lines (Outside Contacts)
open Epoch.Group
variable {full : Bench} {after : Rows 6}


variable {cmd : SCall} {cs : List SCall} {links : Buckets.Lines.Links}
  {G : Driver K} {Y : Bank W} {idx : IndexState hp}

open Buckets (Fleet)
open IntervalTree.BucketMemory.Native (Joint Aligned Transition roomPeak roomCost)
open IntervalTree.BucketMemory (Valid Distinct)
variable {c : Config} {i l : ℕ} {f g : Fleet} {k : Rows 6} {r : Driver.Row}

variable {A : ArchiveRows}
variable {S : Scratch Y} {v : Roster.Image a} {addr : Address → ℕ} {td : TicketTree.Directory}

set_option maxRecDepth 4096 in
theorem Registered.consume (S : Scratch Y)
    (prior : Registered Y a idx (.erase l::cs) ⟨s.extra,h⟩ c f A)
    (eq : s.heap=h ∪ frame) (apart : h.Disjoint frame)
    (guard : G.Guard s) (cursor : G.cursor=Y.saved 19) (handler : G.erase=S.remove) :
    let dest := idx.db.links.actual.owner l
    let next := (one a idx (.erase l)).ret.data
    ∃i r t k g n,s.extra G.cursor=.ptr i ∧ h.lookup i=some r ∧
      decide (r 1=.nil)=Driver.kind (.erase l) ∧
      (G.callee (.erase l)).Runs (G.loaded s i r) t n (s.size+roomPeak f c.page dest) ∧
      (Routine.seq (port 0) (G.fetch.code (port 0)) G.dispatch).Runs
        s t (n+14) (s.size+roomPeak f c.page dest) ∧
      t.heap=k ∪ frame ∧ k.Disjoint frame ∧ t.extra G.cursor=r 0 ∧
      Registered Y a next cs ⟨t.extra,k⟩ c g A ∧
      Transition c.registry c.extra c.pages c.page c.point h k f g next.db ∧
      c.space k g≤c.space h f ∧ n+14+c.assets g≤c.assets f+roomCost f c.page true dest+212 := by
  obtain ⟨i,r,ptr,rd,kind,get,_⟩ := prior.pending.fetch eq cursor
  obtain ⟨start,w,fb,_,_,_,args,_⟩ := prior.shift cursor ptr rd
  obtain ⟨heap,regs,_,_,_,arg,_⟩ := G.loaded_ports s i r
  obtain ⟨t,k,g,n,go,post,dis,fixed,remaining,edit,space,paid⟩ :=
    start.remove S (heap.trans eq) apart args.2.2.2 (arg.trans args.2.1)
  have selected : (G.callee (.erase l)).Runs (G.loaded s i r) t n
      (s.size+roomPeak f c.page (idx.db.links.actual.owner l)) := by
    change G.erase.Runs _ _ _ _
    rw [handler]
    exact go
  have result := Routine.seq_runs (port 0) get (G.dispatch_runs guard kind selected)
  refine ⟨i,r,t,k,g,n,ptr,rd,kind,selected,result.mono (by omega) (by omega),post,dis,
    ?_,remaining,edit,space,by omega⟩
  have outside (n) : S.work n≠G.cursor := by rw [cursor];exact S.ranks _ _
  rw [fixed G.cursor outside,regs,Function.update_self]

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller

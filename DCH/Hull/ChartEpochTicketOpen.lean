module

public import DCH.Hull.ChartEpochTicketGrove
public import DCH.Hull.ChartSlotGroveRegister
public import DCH.Hull.ChartSlotOwnerPinSoloCollect
import Mathlib.Tactic

/-! Start a higher-rank deletion on a marked heap. Retain the live directory and the journal stack for the recursive call. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}

variable {scope : Option (Finset ℕ)}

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

open Buckets.Lines (Restored SeparateAt Returned Intact)
open BucketMemory.Native.Historical (Preserves)
variable {td : TicketTree.Directory} {xs : List ℕ}
  {w book z newBook outer inner : Rows 6}
  {H M : Rows 9} {mate next : ℕ→ℕ} {fb : Option FallbackRow} {A : ArchiveRows}
open JoinDelete (inputsAt)
variable {dir : JoinDelete.Physical.Directory} {table : Slot.Table (epochHeight j)}
  {ids : List ℕ} {x : Rows 6} {name : Point → ℕ}

def Bank.writeDesk (Y : Bank W) (s : Memory K 6) (out : Desk) :=
  Y.save s (out.extend ((Y.gather s).extra (R:=37) (K:=2)))

theorem Bank.save_twice (Y : Bank W) (s : Memory K 6) (a b : Bench) :
    Y.save (Y.save s a) b=Y.save s b := by
  unfold Bank.save RegisterMap.store
  congr 1
  funext i
  by_cases mem : ∃j,Y.route j=i
  · obtain ⟨j,rfl⟩ := mem
    rw [RegisterMap.inside,RegisterMap.inside]
  · have off : ∀j,Y.route j≠i := fun j h => mem ⟨j,h⟩
    rw [RegisterMap.outside _ _ _ off,RegisterMap.outside _ _ _ off]
    exact RegisterMap.outside Y.route s.reg a.reg off

theorem Bank.write_twice (Y : Bank W) (s : Memory K 6) (a b : Desk) :
    Y.writeDesk (Y.writeDesk s a) b=Y.writeDesk s b := by
  unfold Bank.writeDesk
  rw [Y.save_twice]
  have restore (u : Bench) : Y.gather (Y.save s u)=u := RegisterMap.gather_store ..
  rw [restore]
  have aux (ext : Fin 2 → Word) : (a.extend ext).extra (R:=37) (K:=2)=ext := by
    funext i
    simp [Store.extra,Store.extend]
  rw [aux]

namespace Bank
variable (Z : Bank W)

def branchCases (miss alt : Code37) : Routine (9+K) 6 :=
  .seq (port 0) (fetch W).code (RegisterMap.program (registeredWith miss alt) Z.route)

theorem branchCases_runs (miss alt : Code37) {n l : ℕ} (go : (registeredWith miss alt).Runs (Z.gather (loaded W t)) full n l) :
    (Z.branchCases miss alt).Runs t (Z.save t full) (n+2) (max t.size l) := by
  have run := RegisterMap.runs (registeredWith miss alt) Z.route (loaded W t).reg go
  unfold gather at run
  rw [RegisterMap.store_gather] at run
  have eq : RegisterMap.store Z.route (loaded W t).reg full=Z.save t full := by
    unfold save RegisterMap.store
    congr 1
    funext i
    by_cases mem : ∃j,Z.route j=i
    · obtain ⟨j,rfl⟩ := mem
      rw [RegisterMap.inside,RegisterMap.inside]
    · have outside : ∀j,Z.route j≠i := fun j h => mem ⟨j,h⟩
      rw [RegisterMap.outside _ _ _ outside,RegisterMap.outside _ _ _ outside]
      exact Function.update_of_ne (outside 38).symm _ _
  rw [eq] at run
  exact (Routine.seq_runs (port 0) (fetch_runs W t) run).mono (by omega) le_rfl

end Bank

def Bank.ContinueRoute (Y : Bank W) (s t : Memory K 6) (n peak : ℕ) :=
  ∀(miss body : Code37) (out : Desk) (w cap : ℕ),body.Runs (desk (Y.gather t)) out w cap →
    (handoff W.erase (Y.branchCases miss (.seq 0 Owner.routeTree body))).Runs s
      (Y.writeDesk t out) (n+1+w) (max peak cap)

def Bank.Opened (Y : Bank W) (a : State hs hp j) (p : Point) (big : 256≤j)
    (live : p∈a.data.live) (t : Memory K 6) (frame : Rows 6) (c : Config) (f : Fleet)
    (scope : Option (Finset ℕ)) (A : ArchiveRows)
    (post : JoinDelete.Physical.Directory → Rows 6 → Rows 9 → (ℕ→ℕ) → Rows 6 → Rows 6 → Prop :=
      fun _ _ _ _ _ _ => True)
    (keep : BlockImage j → Prop := BlockImage.satisfies (Slot.Primary.Grove.Cover a)) :=
  let b := (a.erase p big live).ret
  ∃v addr td dir table ids x w H mate r book g k u inner z,
    W.Entry b v addr td b.book ⟨t.extra,k⟩ scope ∧
    Holds c a dir table ids u x w H mate (some r) book g td v.live ∧
    u.heap=k ∪ frame ∧ k.Disjoint frame ∧
    Protected A k c f w book H mate td v.live (some r) ∧
    Residents (hp:=hp) c f a.data.idx k w book td v.live ∧
    (Y.gather t).reg 37=u.reg 37 ∧ u.heap=w ∪ (book ∪ inner) ∧ w.Disjoint (book ∪ inner) ∧
    Buckets.Lines.Outside c k w book td v.live ∧
    Owner.Directory c g book inner b.data.live ∧
    Owner.RoutedTree a p big live c dir table ids x w z H mate r g book inner (desk (Y.gather t))
      (keep ⟨dir,table,ids,x,w,H,mate,book,g⟩) ∧
    post dir x H mate z (book ∪ inner)

set_option maxRecDepth 4096 in
theorem Bank.Staged.begin_tree_area (big : 256≤j) (live : p∈a.data.live)
    {keep : BlockImage j → Prop} (prior : Y.Staged a ⟨s.extra,h⟩ c f scope A keep)
    (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame) (arg : Argument s p)
    (seen : Visible a p live) (bottom : ¬Owner.rankZero a p live) :
    let n := (Owner.Solo.prior a p live).length
    ∃r,(handoff W.erase (Y.branchWith Owner.routeTree)).Runs s r
      (Epoch.Registry.rate*(j+1)+8*j+35*n+105) (s.size+n) ∧
      Y.ContinueRoute s r (Epoch.Registry.rate*(j+1)+8*j+35*n+105) (s.size+n) ∧
      (∀i,(∀l,Y.saved l≠i) → W.Outside i → i≠W.header.live → i≠W.header.points →
        i≠W.header.arena → r.extra i=s.extra i) ∧
      (∀i∈c.area f,r.heap.lookup i=h.lookup i) ∧
      Y.Opened a p big live r frame c f scope A (keep:=keep) := by
  obtain ⟨v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,start,old,keep_,fleet,cover⟩ := prior
  obtain ⟨t,k,run,heap,away,_,pres,_,_,output⟩ := W.erase_detail s eq dis start p big live arg
  obtain ⟨q,read_,same,regs,_⟩ := recover_runs t heap output
  obtain ⟨l,image,i,eq',dis',entry,ext,ptr,mem,coord⟩ :=
    W.erase_ticket s eq dis start p big live arg run
  have same_ : k=l := (Finmap.union_cancel away dis').mp (heap.symm.trans eq')
  subst l
  have held : W.Preserved s (loaded W q) := by
    intro l out count points arena
    rw [extra_loaded,regs];exact pres l out count points arena
  have moved := old.move (Y.retain held h) (same.trans heap) ext
  have input : (Y.gather (loaded W q)).reg 38=.ptr i := by
    change (loaded W q).reg (port 4)=.ptr i
    simp only [loaded,Store.put,Function.update_self,regs,ptr]
  rw [←regs] at entry
  obtain ⟨full,z,inner,fb,go,more,num,cut,before,off,names,ready⟩ :=
    Owner.registeredRoute_runs a p big live moved entry.indexed.unique mem coord input seen bottom cover
  subst r
  have step := Y.branchWith_runs (t:=q) Owner.routeTree go
  have call := Routine.seq_runs (port 0) run (Routine.seq_runs (port 0) read_ step)
  have first := run.output_size
  have second := read_.output_size
  have saved : Y.gather (Y.save q full)=full := RegisterMap.gather_store ..
  refine ⟨Y.save q full,call.mono (by omega) ?_,?_,?_,?_,image,addr,td,dir,table,ids,x,w,H,mate,fb,book,g,
    k,_,inner,z,Y.entry entry (level_of_layout ready.ready),moved,same.trans heap,away,
    keep_.uptake ext,fleet.uptake ext,?_,before,off,(old.separate.survive ext).1,names,?_,trivial⟩
  · change max s.size (max t.size (max q.size (q.size+_)))≤_
    omega
  · intro miss body out time cap next
    rw [saved] at next
    have routed := Y.branchCases_runs (t:=q) miss (.seq 0 Owner.routeTree body)
      (more miss body out time cap next)
    unfold Bank.writeDesk
    rw [saved,Y.save_twice]
    refine (Routine.seq_runs (port 0) run (Routine.seq_runs (port 0) read_ routed)).mono (by omega) ?_
    change max s.size (max t.size (max q.size (max (q.size+_) cap)))≤_
    omega
  · intro i off tree live points arena
    rw [Y.save_kept i off,regs]
    exact pres i tree live points arena
  · intro j hj
    have old := ext.outside j (fleet.joint.live hj)
      (fun hit => fleet.away j (.inr (.inr (.inl hit))) hj)
      (fun hit => fleet.away j (.inr (.inr (.inr hit))) hj)
    have live := (fleet.uptake ext).joint.live hj
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp live
    have prior : (w ∪ (book ∪ inner)).lookup j=some row := by
      rw [←before]
      change q.heap.lookup j=some row
      rw [same,heap,Finmap.lookup_union_left live,rd]
    have growth := Owner.Solo.union_grow ready.kept ready.apart _ _ prior
    change (desk full).heap.lookup j=_
    rw [ready.split,growth,←old.1,rd]
  · rw [saved];exact num
  · rw [saved];exact ready

set_option maxRecDepth 4096 in
theorem Bank.Staged.begin_tree (big : 256≤j) (live : p∈a.data.live)
    (prior : Y.Staged a ⟨s.extra,h⟩ c f scope A (BlockImage.satisfies (Slot.Primary.Grove.Cover a)))
    (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame) (arg : Argument s p)
    (seen : Visible a p live) (bottom : ¬Owner.rankZero a p live) :
    let n := (Owner.Solo.prior a p live).length
    ∃r,(handoff W.erase (Y.branchWith Owner.routeTree)).Runs s r
      (Epoch.Registry.rate*(j+1)+8*j+35*n+105) (s.size+n) ∧
      (∀i,(∀l,Y.saved l≠i) → W.Outside i → i≠W.header.live → i≠W.header.points →
        i≠W.header.arena → r.extra i=s.extra i) ∧
      Y.Opened a p big live r frame c f scope A := by
  obtain ⟨r,run,_,regs,_,opened⟩ := prior.begin_tree_area big live eq dis arg seen bottom
  exact ⟨r,run,regs,opened⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller

module
public import DCH.Unified.Merger.DisjointCoreBack.Handoff
public import DCH.Unified.Merger.DisjointCoreBack.Events
public import DCH.Unified.Merger.DisjointCoreBack.HitTransfer
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row Mem Micro Split)
open FingerTree24Mut (Step)
open MergerBands
open scoped Classical

open DisjointCoreFront PerturbCmp Filter MergerCharges
open TieBookWrapper (values delivered Returned)
open DCH.JoinDelete.Physical (Directory)

structure BackInput (d : Directory) (r : ℕ) (I : Inputs) (K : Finset Point)
    (side : Bool) (q : Point) (L : List Point) (J : Inputs) (G : Finset Point)
    (flip : Bool) (u u' : Point → ℕ) (k workFront workTP : ℕ) (p : Plan) (f : Heap)
    extends Stages p where
  edit : PerturbedEdit I K side q L J G flip
  old : Data
  prior : ∀ᶠ t in levels, Certificate t (painted t I K) old
  price : k = priced extra_core I old.selected old.reserve
  root : p.hull.root = r
  dir : DirStored10 d f J.points
  schedule : ∀ᶠ t in levels, ScheduleAt p.events t (painted t I K) (painted t J G)
  isolated : Isolation p
  rows : ∀ qs rs H, Joined p qs rs H →
    ∃ h y g tab, Partition p H h f ∧ Repair d I J K G q u u' p y g ∧
      Placement g h y.all.toFinset tab ∧ (∀ v ∈ y.all, OwnerSlots y v (tab v)) ∧ Origins.Exact y tab ∧
      HitIndex y tab ∧ HitBalance.Complete y tab ∧
      Nonempty (Fees I J L old y workFront workTP (p.units qs rs)) ∧
      ∀ᶠ t in levels, Renewal p old y (painted t I K) (painted t J G) t

variable {d : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {q : Point}
  {side flip : Bool} {L : List Point} {u u' : Point → ℕ} {p : Plan}
  {k workFront workTP : ℕ} {f : Heap}

theorem BackInput.last (a : BackInput d r I K side q L J G flip u u' k workFront workTP p f)
    (qs rs H) (done : Joined p qs rs H) :
    ∃ h, ReadyAt p flip (values d J G u') (delivered I J q) H h f := by
  obtain ⟨h,_,_,_,sp,b,placed,_⟩ := a.rows _ _ _ done
  obtain ⟨t,boxes⟩ := sp.read done a.isolated a.toStages
  obtain ⟨path,ready,one⟩ := b.ready a.edit
  have low := Hull.placedLow b.layout placed
  exact ⟨_,low.route path,t,boxes,low.ready ready,one⟩

def Return (flip : Bool) (d : Directory) (I J : Inputs) (G : Finset Point)
    (q : Point) (u : Point → ℕ) (t : Store R_back 10) (h f : Heap) :=
  if flip then t.heap = h ∪ f ∧ h.Disjoint f ∧ t.reg zero = .ptr (u q)
  else Returned (values d J G u) t.heap h f (t.reg zero) (delivered I J q)

theorem returned {t : Store R_back 10} {h : Heap} (e : PerturbedEdit I K side q L J G flip)
    (a : Delivery flip (values d J G u') (delivered I J q) t.heap h f (t.reg zero)) :
    Return flip d I J G q u' t h f ∧ h.Disjoint f := by
  cases e with
  | replace => exact ⟨a,by obtain ⟨_,_,_,sep,_⟩ := a.parts;exact sep⟩
  | flip _ _ m =>
    have eq : delivered I I q = [q] := ite_eq_left (Tie.visible_point m)
    rw [eq] at a
    exact ⟨⟨a.1.eq,a.1.sep,a.2⟩,a.1.sep⟩

theorem restoration (a : BackInput d r I K side q L J G flip u u' k workFront workTP p f)
    {qs rs H h} (done : Joined p qs rs H)
    (ready : ReadyAt p flip (values d J G u') (delivered I J q) H h f)
    (sep : (p.hull.heap (values d J G u') (delivered I J q) h).Disjoint f) :
    ∃ k', CoreRep d r J G u' k' (p.hull.heap (values d J G u') (delivered I J q) h) ∧
      (∀ w ∈ I.visible, w ≠ q → u' w = u w) ∧
      workFront+workTP+p.work rs (delivered I J q).length+k' ≤ k+C_back*units I J L := by
  obtain ⟨g,y,base,tab,sp,b,placed,slots,origins,hits,full,⟨fees⟩,renew⟩ := a.rows _ _ _ done
  obtain ⟨_,one,first_⟩ := ready.tape
  obtain ⟨t,_,two,second_⟩ := sp.read done a.isolated a.toStages
  have eq := sameCore (Hull.split_strip first_ one) (Hull.split_strip second_ two)
  subst g
  have layout := b.tagged (t.move (fun d i m => Hull.tracks b.layout placed d
    (by rw [(b.relabel d).1];exact m)))
  have ok := (b.ready a.edit).2.1
  have live := Hull.publishPlacement b.layout placed
  obtain ⟨order,stable⟩ := b.names.order a.edit
  have graph := layout.graph ok
  rw [a.root] at graph
  have logic := b.index.logical done a.prior renew layout ok a.edit.pivot.2.2.2 hits full order
    (rimSplice a.edit b.arcs)
  refine ⟨_,⟨y,_,tab,⟨graph,live,slots,origins,hits⟩,logic,⟨?_,a.dir.2,b.base⟩,rfl⟩,stable,?_⟩
  · intro w m n
    obtain ⟨_,lk,_⟩ := a.dir.1 w m
    exact sep _ (Finmap.mem_keys.mp n) (Finmap.mem_of_lookup_eq_some lk)
  rw [a.price]
  exact settlement a.edit done (schedule_bound a.edit a.schedule) fees

end DCH.Unified.Merger.DisjointCoreBack

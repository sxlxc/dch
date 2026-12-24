module

public import DCH.Hull.ChartBucketRisePatchPorts
import Mathlib.Tactic

/-! A local fork layout and its child interfaces jointly reconstruct both searchable directories, including their physical addresses. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys (Page Item Key)
open Sentinels.Symbolic.RecordKeys
local notation "ρ" => BTree.Addressed.DirectoryMachine.row
open Merger.Physical.BridgeCode (Script Atom ops assign)
open PageEditMachine (Kept Ref keyRow descRow)
open QueryPageMachine (separator endpoint midpoint)
open PageKeyMachine (KeyAt CutAt)
open scoped Classical

variable {α : Type} {addr slot : α→ℕ} {fb : Row} {tag : Point→ℕ}
    {l r : Page α} {h k : Rows 4} {i j d n hd a b x y z u v w : ℕ}


open PairPage (mask mask_keep mask_lookup mask_keys)
open NavigationBuildMachine (Bounds)
open QueryPageMachine (directory)
open BTree.Addressed.DirectoryMachine (Stored)
local notation "nodes" => PageCollectMachine.items

variable {L R p : Ports} {src dst : Item α → Ports → ℕ → Prop} {A B : Finset ℕ}
  {base : Rows 4} {arg : ℕ} {e : Item α}


structure Binding (addr slot : α → ℕ) (fb : Row) (tag : Point → ℕ) (h : Rows 4)
    (l : Page α) (p : Ports) : Prop where
  desc : h.lookup p.descriptor=some (descRow p.first p.last p.root)
  lower : h.lookup p.first=some (keyRow (endpoint l.low))
  upper : h.lookup p.last=some (keyRow (endpoint l.high))
  dir : Stored (fun c => addr c.data) h (directory l) p.root
  nav : ∃key,PageSeekMachine.Stored addr slot fb tag h l p.node p.descriptor key
  low : KeyAt h fb p.low l.low
  high : KeyAt h fb p.high l.high
  valid : (∀z∈l.low.origin,z.Valid tag) ∧ ∀z∈l.high.origin,z.Valid tag

theorem Binding.ready (b : Binding addr slot fb tag h l p) :
    Ready addr slot fb tag h l p.node p.low p.high :=
  ⟨⟨_,b.nav⟩,b.low,b.high,b.valid⟩

theorem Binding.mono (b : Binding addr slot fb tag h l p) (keep : Kept h k) :
    Binding addr slot fb tag k l p := by
  obtain ⟨key,stored⟩ := b.nav
  exact ⟨keep _ _ b.desc,keep _ _ b.lower,keep _ _ b.upper,b.dir.mono keep,
    ⟨key,stored.mono keep⟩,keep_key b.low keep,keep_key b.high keep,b.valid⟩

theorem Supply.bind (s : Supply addr slot fb tag h e p arg)
    (read_ : h.lookup p.node=some (terminal p.descriptor (addr e.data) arg)) :
    Binding addr slot fb tag h (.tip e) p := by
  have ref : Ref addr h (.tip e) p.descriptor := ⟨_,_,_,s.desc,s.lower,s.upper,s.dir⟩
  rw [←s.port] at read_
  exact ⟨s.desc,s.lower,s.upper,s.dir,⟨_,.tip read_ (s.port.symm ▸ s.cut) s.valid.1 ref⟩,s.low,s.high,s.valid⟩

theorem Binding.link (left : Binding addr slot fb tag h l L)
    (right : Binding addr slot fb tag h r R)
    (nav : h.lookup n=some (forkRow x d L.node R.node))
    (sep : h.lookup x=some (sepRow L.high R.low))
    (desc : h.lookup d=some (descRow L.first R.last y))
    (num : h.lookup y=some (route l r L.root R.root)) :
    Binding addr slot fb tag h (.link l r) (L.pair R n d y) := by
  have dir : Stored (fun c => addr c.data) h (directory (.link l r)) y :=
    .fork (separator l.high r.low) (QueryPageMachine.separator_value l.high r.low) num left.dir right.dir
  have ref : Ref addr h (.link l r) d := ⟨_,_,_,desc,left.lower,right.upper,dir⟩
  have cut : CutAt h fb x (.separator l.high r.low) := by
    refine ⟨_,_,.nil,?_,left.high,right.low⟩
    have cast : ((Physical.Entry.cutTag (.separator l.high r.low)).val:ℝ)=1 := by norm_num [Physical.Entry.cutTag]
    rw [cast];exact sep
  have valid : ∀z∈(Cut.separator l.high r.low).origin,z.Valid tag :=
    fun z mem => (List.mem_append.mp mem).elim (left.valid.2 z) (right.valid.1 z)
  obtain ⟨_,lhs⟩ := left.nav
  obtain ⟨_,rhs⟩ := right.nav
  exact ⟨desc,left.lower,right.upper,dir,⟨_,.fork cut valid nav ref lhs rhs⟩,left.low,right.high,
    left.valid.1,right.valid.2⟩

theorem Foot.bind (f : Foot addr src h l p A)
    (external : ∀e∈nodes l,∀v arg,src e v arg → Supply addr slot fb tag h e v arg) :
    Binding addr slot fb tag h l p := by
  induction f with
  | tip rd supply => exact (external _ List.mem_cons_self _ _ supply).bind rd
  | fork _ _ site cut desc num _ _ il ir =>
    exact (il fun e he => external _ (List.mem_append_left _ he)).link
      (ir fun e he => external _ (List.mem_append_right _ he)) site.nav cut desc num

theorem Foot.under (f : Foot addr src h l p A)
    (external : ∀e∈nodes l,∀v arg,src e v arg → Supply addr slot fb tag k e v arg)
    (same : ∀i∈A,k.lookup i=h.lookup i) :
    Binding addr slot fb tag k l p :=
  (f.move same (fun _ _ _ _ hi => hi)).bind external

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch

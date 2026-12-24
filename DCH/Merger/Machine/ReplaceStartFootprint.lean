module

public import DCH.Merger.Machine.ReplaceStartVisible
public import DCH.Merger.Machine.ReplaceKeepPublic

/-! Protection of the two source lists, all public handles, and the
ray directory during finite bridge allocation. Only private rooms can
be overwritten. New rows lie outside all three areas. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean
open scoped Classical



namespace Startup
namespace Source
variable {I : Inputs} {h : Storage} {A B : List Cell} {loc : Point→ℕ}
    {room : Point → Bool → ℕ} {ids : List ℕ} {out : Mem}

open Reclaim (Keeps)
namespace Layout
variable {u : Layout} {k : Storage} {j : ℕ} {q : Point}

open Matching
variable {t : Leads} {ms : List Match} {v : Match} {dir : ℕ} {addr : Tagged→ℕ}
  {z : Tagged} {g : Bool}

def Private (u : Layout) (i : ℕ) := ∃q∈u.coords,∃g,u.room q g=i

def Protect (u : Layout) (h k : Storage) := ∀i∈h.keys,¬u.Private i → Keeps h k i

def Aligned (u : Layout) (t : Leads) := t.left=u.A ∧ t.right=u.B

theorem Aligned.source (same : u.Aligned t) : t.source=u.source := by
  funext d
  cases d
  · exact same.1
  · exact same.2

theorem Primary.off (p : u.Primary I h) (m : j∈u.owned) : ¬u.Private j := by
  rintro ⟨x,mx,b,eq⟩
  exact p.private_ x mx b (eq ▸ m)

theorem Base.live (p : u.Base I h) (pr : u.Private j) : j∈h.keys := by
  obtain ⟨x,m,b,rfl⟩ := pr
  exact p.room_live m b

theorem Protect.fields (keep : u.Protect h k) (p : u.Primary I h) :
    Reclaim.SourceFields h k u.root u.l u.r u.A u.B u.es := by
  have stay := Reclaim.sources (root:=u.root) (l:=u.l) (r:=u.r) (A:=u.A) (B:=u.B) (es:=u.es)
    (fun i m => keep i (p.rows m) (p.off m))
  refine ⟨?_,stay.body,stay.handle⟩
  intro i m f _
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact stay.entry.word f
  · exact stay.left.word f
  · exact stay.right.word f

theorem Directory.stable (w : u.Directory dir h) (p : u.Primary I h)
    (hold : u.Protect h k) : u.Directory dir k := by
  obtain ⟨main,cache,table,reserved,sep,m⟩ := w
  have safe : ¬u.Private dir := by
    rintro ⟨x,mx,b,eq⟩
    exact sep x mx b eq
  have stay := hold _ m safe
  have root : u.root∈u.owned := List.mem_cons_self
  exact ⟨((hold _ (p.rows root) (p.off root)).word 0).trans main,
    fun i => (stay.word _).trans (cache i),fun i => (stay.word _).trans (table i),
    reserved,sep,stay.live m⟩

theorem Protect.trans {a : Storage} (old : u.Protect h k) (fresh : u.Protect k a) : u.Protect h a :=
  fun i m no => (show a.lookup i=k.lookup i from fresh i ((old i m no).live m) no).trans (old i m no)

theorem keeps_of_reads {i : ℕ} (fields : ∀f : Fin 9,read k i f=read h i f) : Keeps h k i := by
  unfold Keeps
  unfold FingerTree.Code.read at fields
  cases x : k.lookup i <;> cases y : h.lookup i <;> simp [x,y] at fields ⊢
  exact funext fields

theorem Primary.visible_cell (p : u.Primary I h) (a : u.Aligned t) (s : Shared I t)
    {c : Cell} (m : c∈t.visible) : c.point∈u.coords ∧ read h c.addr 2=some (.ptr (u.locateAt c.point)) := by
  rcases s.aliasing c m with l|r
  · have one : c∈u.A := a.1 ▸ l
    exact ⟨List.mem_map_of_mem (List.mem_append_left _ one),p.backlink (d:=false) one⟩
  · have two : c∈u.B := a.2 ▸ r
    exact ⟨List.mem_map_of_mem (List.mem_append_right _ two),p.backlink (d:=true) two⟩

end Layout

end Source

end Startup

end DCH.Merger.Physical.PaperReplace

module

public import DCH.Merger.Machine.ReplaceStartRecords

/-! Install the public-to-owner links in one pass. The output
retains the original crossing order for the site directory merge. -/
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

open Source
open Source.Layout (Crossing)
open Reclaim (Keeps)
namespace Catalog
variable {I : Inputs} {d g : Bool} {h k b : Storage} {i j : ℕ} {ids : List ℕ} {u : Layout}
  {addr : Tagged→ℕ} {cs : List Crossing} {c : Crossing} {q : Point} {dir : ℕ}

variable {rs : List Record} {r : Record} {z : Tagged} {m : Storage}

local notation "base_" => Anchor u I dir addr h
local notation "row_" => ArchiveRow h I u.owned u.room dir addr
local notation "stations_" => ((fun q => u.room q true) '' (I.points : Set Point))

def owners (d : Bool) (h : Storage) (cs : List Crossing) :
    TimeM ℕ (Storage × List Record) := do
  let y ← provision d h cs
  TimeM.tick (8*y.2.length+1)
  let heap ← link y.1 (y.2.map Record.stamp)
  pure (heap,y.2)

structure Active (u : Layout) (I : Inputs) (d : Bool) (dir : ℕ) (addr : Tagged→ℕ)
    (h : Storage) (rs : List Record) : Prop where
  anchor : Anchor u I dir addr h
  blank : u.Clear h
  data : Records u I addr rs
  private_ : ∀i∈privateRows rs, ArchiveRow h I u.owned u.room dir addr i
  distinct : (privateRows rs).Nodup
  pairs : ∀r∈rs,r.owner.Active h
  faces : ∀r∈rs,(r.frontier d).Stored h

def stamps (rs : List Record) := rs.map Record.stamp

theorem stamp_ids (rs : List Record) :
    (stamps rs).map Prod.snd=rs.map (fun r => r.event.id) := by rw [stamps,List.map_map]; rfl

theorem Records.stamps_safe (data : Records u I addr rs) (a : base_) :
    Outside u I dir (stamps rs) ∧ EqualityIndex.Stamped h (link h (stamps rs)).ret (stamps rs) := by
  have event : ∀i∈(stamps rs).map Prod.snd,∃z∈I.eventSet,addr z=i := by
    rw [stamp_ids]
    intro i m
    obtain ⟨r,mr,rfl⟩ := List.mem_map.mp m
    exact ⟨_,data.issued mr,(data.address r mr).symm⟩
  refine ⟨?_,link_spec _ _ ?_ (by rw [stamp_ids];exact data.distinct a)⟩
  · intro i m
    obtain ⟨z,mz,rfl⟩ := event i m
    have info := a.event mz
    exact ⟨info.2.2.1,info.2.1,info.2.2.2⟩
  · intro i m
    obtain ⟨z,mz,rfl⟩ := event i m
    exact (a.event mz).1

theorem Prepared.active (p : Prepared h k d cs rs) (a : base_) (blank : u.Clear h)
    (data : Records u I addr rs) :
    let out := (link k (stamps rs)).ret
    Active u I d dir addr out rs ∧ out.keys.card=h.keys.card+3*cs.length := by
  have grown := a.extend p.space
  obtain ⟨safe,w⟩ := data.stamps_safe grown
  obtain ⟨kept,clear⟩ := grown.stamp w safe
  let out := (link k (stamps rs)).ret
  have priv (i) (m : i∈privateRows rs) : ArchiveRow out I u.owned u.room dir addr i :=
    preserved (a.new p.space m) (w.1 ▸ p.space.listed _ m)
  have stay (i) (m : i∈privateRows rs) : Keeps k out i := by
    apply untouched w
    rw [stamp_ids]
    intro seen
    obtain ⟨r,mr,eq⟩ := List.mem_map.mp seen
    exact (priv _ m).events _ (data.issued mr) (eq.symm.trans (data.address _ mr))
  refine ⟨⟨kept,clear (clear_alloc blank p.space),data,priv,p.space.nodup,?_,?_⟩,?_⟩
  · intro r m
    have init := p.ready r m
    have ref := w.2.1 r.first r.event.id (List.mem_map_of_mem (f:=Record.stamp) m)
    have held := (rows_of m).2
    exact ⟨⟨ref,((stay _ (held false)).word 3).trans init.next,(priv _ (held true)).live,init.off⟩,
      fun g => ((stay _ (held g)).word 0).trans (init.idle g)⟩
  · intro r m
    have stored := (p.ready r m).stored
    have f := stay _ (rows_of m).1
    exact ⟨f.column stored.column,fun g => (f.word _).trans (stored.shells g)⟩
  · rw [w.1,p.size]

theorem provision_all (a : base_) (blank : u.Clear h) (origin : u.Addresses I addr cs) (d : Bool) :
    let run := owners d h cs
    run.time=45*cs.length+3 ∧ Active u I d dir addr run.ret.1 run.ret.2 ∧
      run.ret.2.map Record.event=cs ∧ run.ret.1.keys.card=h.keys.card+3*cs.length := by
  obtain ⟨time,p⟩ := provisioned d h cs
  obtain ⟨ok,len⟩ := p.active a blank (p.records origin)
  simp only [owners,TimeM.ret_bind,TimeM.ret_pure,TimeM.time_bind,TimeM.time_tick,
    TimeM.time_pure,link_time,List.length_map,p.len,time]
  exact ⟨by omega,ok,p.events,len⟩

end Catalog

end Startup

end DCH.Merger.Physical.PaperReplace

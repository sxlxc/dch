module

public import DCH.Merger.Machine.CertificateCrossingStream
public import DCH.Merger.Machine.CertificateRepairQueues

/-! Feed ordered edge-pair tests directly into the local certificate
difference. A single native call starts with the old boundary archive
and proposed source edges. No new stream or intersection is supplied. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.CertificateDifference
open PointerMachine FingerTree.Code SourceSplice Set Overlay CertificateEventDelta
open scoped Classical

def Proposal.before (p q : Proposal) : Prop :=
  min p.edges.b.1 p.edges.d.1 ≤ max q.edges.a.1 q.edges.c.1

private theorem increasing_hit {p q : Proposal} (lt : p.before q) {r s : Row}
    (a : p.hit=some r) (b : q.hit=some s) : r.2<s.2 := by
  have u := (p.hit_iff.mp a).2.1
  have v := (q.hit_iff.mp b).2.1
  exact (lt_min u.1.2 u.2.2).trans_le lt |>.trans (max_lt v.1.1 v.2.1)

theorem produced_strict {ps : List Proposal} (order : ps.Pairwise (fun p q => q.before p)) :
    (produced ps).Pairwise (fun a b => a.2<b.2) := by
  rw [produced,List.pairwise_reverse]
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have ⟨at_,tail⟩ := List.pairwise_cons.mp order
    cases eq : p.hit with
    | none => simpa [eq] using ih tail
    | some r =>
      simp only [List.filterMap_cons,eq,List.pairwise_cons]
      exact ⟨fun s hs => by obtain ⟨q,hq,hr⟩ := List.mem_filterMap.mp hs;exact increasing_hit (at_ q hq) hr eq,ih tail⟩

theorem produced_columns (ps : List Proposal) (x : ℝ) :
    x∈(produced ps).map Prod.snd ↔ ∃ p∈ps,p.edges.Meets x := by
  constructor
  · rintro h
    obtain ⟨r,has,rfl⟩ := List.mem_map.mp h
    obtain ⟨p,mem,eq⟩ := List.mem_filterMap.mp (List.mem_reverse.mp has)
    exact ⟨p,mem,(p.hit_iff.mp eq).2⟩
  · rintro ⟨p,mem,yes⟩
    exact List.mem_map.mpr ⟨(p.row,x),List.mem_reverse.mpr (List.mem_filterMap.mpr ⟨p,mem,p.hit_iff.mpr ⟨rfl,yes⟩⟩),rfl⟩

theorem produced_addresses {ps : List Proposal} (ids : (ps.map Proposal.row).Nodup) : (addresses (produced ps)).Nodup := by
  suffices ((ps.filterMap Proposal.hit).map Prod.fst).Sublist (ps.map Proposal.row) by
    simpa [produced,addresses] using this.nodup ids
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have tail := ih (List.nodup_cons.mp ids).2
    cases eq : p.hit with
    | none => simpa [eq] using tail.cons p.row
    | some r => simpa [eq,(p.hit_iff.mp eq).1] using tail.cons_cons p.row

def buildAndExtract : Routine R F := .seq 5 produce
  (.seq 5 ((.seq (assign (.copy 38 36)) (assign (.copy 20 38)) : Code).code 5) both)

theorem produced_from_stream {S V T G H U W lo hi} {prior : List (SiteBand S V G)} {next : List (SiteBand S T H)}
    (old : SiteBand.Tiling U lo hi prior) (now : SiteBand.Tiling W lo hi next)
    (s : Mem) (ps : List Proposal) (xs : List Row) (rx : Resident s.heap prior xs)
    (stored : ∀ p∈ps,p.Stored s.heap) (sep : Apart ps) (ids : (ps.map Proposal.row).Nodup)
    (src : Links s.heap 8 (ps.map Proposal.row) .nil) (away : (addresses xs).Disjoint (ps.map Proposal.row))
    (rep : ∀ {heap}, Stream heap (produced ps) → Resident heap next (produced ps))
    (proposals : s.reg 36=nextAt (ps.map Proposal.row) .nil) (archive : s.reg 38=Incidence.head xs)
    (nul : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) (out : s.reg 20=.nil) :
    let ys := produced ps
    ∃ u t, buildAndExtract.Runs s t ((produceStep.cost+2)*ps.length+90*(xs.length+ys.length)+32) s.size ∧
      Queues u t S xs ys (bandTags lo hi prior \ bandTags lo hi next) (bandTags lo hi next \ bandTags lo hi prior) ∧
      u.heap.keys=s.heap.keys ∧ Clean s u (ps.map Proposal.row) ∧ u.reg 0=s.reg 0 ∧ u.reg 3=s.reg 3 := by
  obtain ⟨a,init,keys,head_,stream,frame,keep⟩ := produce_run ps s stored sep ids src proposals nul zero out
  let ys := produced ps
  let u := (a.put 36 (a.reg 38)).put 38 (a.reg 20)
  have prep : (.seq (assign (.copy 38 36)) (assign (.copy 20 38)) : Code).exec a=some u := rfl
  have key : u.heap.keys=s.heap.keys := keys
  have first : Resident u.heap prior xs := {rx with stream:=rx.stream.frame (fun b mem f => frame b f (.inl (away mem)))}
  have second : Resident u.heap next ys := rep stream
  obtain ⟨t,queues⟩ := extract old now u first second ((keep 5 (by decide) (by decide)).trans nul)
    ((keep 19 (by decide) (by decide)).trans zero) ((keep 38 (by decide) (by decide)).trans archive) head_
  have combined := Routine.seq_runs 5 init (Routine.seq_runs 5 (Script.sound _ 5 prep).1 queues.run)
  have size : a.size=s.size := congrArg Finset.card keys
  refine ⟨u,t,combined.mono ?_ ?_,queues,key,frame,keep 0 (by decide) (by decide),keep 3 (by decide) (by decide)⟩
  · change (_*ps.length+4)+1+(3+1+(90*(_+_)+23))≤_;dsimp only [ys];omega
  · change max s.size (max a.size a.size)≤s.size;simp [size]

theorem produced_difference {S V T G H U W lo hi} {prior : List (SiteBand S V G)} {next : List (SiteBand S T H)}
    (old : SiteBand.Tiling U lo hi prior) (now : SiteBand.Tiling W lo hi next)
    (s : Mem) (ps : List Proposal) (xs : List Row) (rx : Resident s.heap prior xs)
    (stored : ∀ p∈ps,p.Stored s.heap) (sep : Apart ps) (ids : (ps.map Proposal.row).Nodup)
    (src : Links s.heap 8 (ps.map Proposal.row) .nil) (away : (addresses xs).Disjoint (ps.map Proposal.row))
    (order : ps.Pairwise (fun p q => q.before p))
    (cover : ∀ x, (∃ p∈ps,p.edges.Meets x) ↔ x∈CertificateEventDelta.columns next)
    (proposals : s.reg 36=nextAt (ps.map Proposal.row) .nil) (archive : s.reg 38=Incidence.head xs)
    (nul : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) (out : s.reg 20=.nil) :
    let ys := produced ps
    ∃ u t, buildAndExtract.Runs s t ((produceStep.cost+2)*ps.length+90*(xs.length+ys.length)+32) s.size ∧
      Queues u t S xs ys (bandTags lo hi prior \ bandTags lo hi next) (bandTags lo hi next \ bandTags lo hi prior) ∧
      u.heap.keys=s.heap.keys ∧ Clean s u (ps.map Proposal.row) ∧ u.reg 0=s.reg 0 ∧ u.reg 3=s.reg 3 := by
  apply produced_from_stream old now s ps xs rx stored sep ids src away _ proposals archive nul zero out
  intro heap stream
  have strict := produced_strict order
  exact Resident.unique_columns (strict.imp (fun h => h.le))
    (fun x => (produced_columns ps x).trans (cover x)) (List.pairwise_map.mpr (strict.imp (fun h => h.ne))) stream (produced_addresses ids)

end DCH.Merger.Physical.BridgeCode.CertificateDifference

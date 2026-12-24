module

public import DCH.Unified.Merger.SiteWorklist.Events
public import DCH.Unified.Merger.SiteWorklist.Accounting
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

open DCH.Merger Fusion Set

namespace Atlas
variable {S T U V : Finset Point} {H K : Finset Shortcut} {d : Atlas S T H}
  {e : Atlas T S K} {xs ys a b : List Site} {l r : ℝ} {h k : Rows 10}

structure Certificate (d : Atlas S T H) (e : Atlas T S K) (l r : ℝ)
    (a b : List Site) (ps : List (CertifiedPiece S T H K)) : Prop where
  published : Published d e a b ps
  tiles : CertifiedPiece.Tiles l r ps
  ordered : (crossings ps).Pairwise (fun u v => u.1 ≤ v.1)
  unique : (crossings ps).Nodup
  exact : ∀ z : Point, z ∈ crossings ps ↔
    z.1 ∈ Icc l r ∧ z ∈ upperHull S ∧ z ∈ upperHull T

theorem Layout.certificate {m n} (plan : Layout d e U V l r xs ys)
    (width : l < r) (one : d.Environment U h) (two : e.Environment V k)
    (forward : Refinement h xs a m) (reverse : Refinement k ys.reverse b n) :
    ∃ ps, Certificate d e l r a b ps := by
  obtain ⟨⟨ps,pub,tile⟩,complete⟩ := plan.decode one two forward reverse
  obtain ⟨sorted,range,_⟩ := ordered tile
  refine ⟨ps,pub,tile,sorted.sublist (List.dedup_sublist _),List.nodup_dedup _,?_⟩
  intro z
  constructor
  · intro mem
    refine ⟨range z (List.mem_dedup.mp mem),?_⟩
    rcases List.mem_append.mp ((pub.exact z).mp mem) with hit|hit
    · exact event_sound one.cuts hit
    exact (event_sound two.cuts hit).symm
  rintro ⟨col,u,v⟩
  exact (pub.exact z).mpr (complete width z col u v)

variable {s : Memory} {base g : Rows 10} {w v : Word} {packets : List Site}
    {bs : List (SiteBand S T H)} {forward backward : Site → Prop}

/-- The interval layout is a precondition on the two input streams.
The two refinement traces determine the leaves and their witnesses. -/
theorem staged_certified_runs (codec : Codec S T H)
    (trees : WorklistRep base v packets g)
    (spans : Link g w (bs.map codec.pack).reverse h)
    (pending : WorklistRep h ((view s).reg 32) xs s.heap)
    (len : packets.length = (SiteBand.fuse bs).length)
    (rules : Rules h forward) (ok : ∀ x ∈ xs, forward x)
    (second : ∀ k, Seed.Contains base k → Rules k backward)
    (valid : ∀ jobs, Packet.Attached packets ((SiteBand.fuse bs).map codec.pack) jobs →
      ∀ y ∈ jobs, backward y)
    (one : d.Environment U h) (two : ∀ k, Seed.Contains base k → e.Environment V k)
    (width : l < r) (plan : ∀ jobs,
      Packet.Attached packets ((SiteBand.fuse bs).map codec.pack) jobs →
        Layout d e U V l r xs jobs) :
    ∃ (t : Memory) (archive : Word) (k : Rows 10) (a b jobs : List Site)
        (m n work : ℕ) (ps : List (CertifiedPiece S T H K)),
      stagedWorklistRoutine.Runs (s.extend ![w,v]) (t.extend ![archive,v])
        work (s.size+protectedSpace*(2+mass xs+mass packets)) ∧
      WorklistRep base archive a.reverse k ∧ WorklistRep k ((view t).reg 34) b.reverse t.heap ∧
      Refinement h xs a m ∧ Packet.Attached packets ((SiteBand.fuse bs).map codec.pack) jobs ∧
      Refinement k jobs.reverse b n ∧ (∀ y ∈ a++b, y.cell.closed = true) ∧
      Certificate d e l r a b ps ∧
      work + rate*(reserve a + reserve b) ≤ rate*(reserve xs + reserve packets) +
        m + n + overhead bs.length packets.length := by
  obtain ⟨t,ptr,k,a,b,jobs,m,n,work,go,out,stack,ra,attach,rb,live,paid⟩ :=
    stagedWorklistRoutine_runs codec trees spans pending len rules ok second valid
  obtain ⟨ps,cert⟩ := (plan _ attach).certificate width one (two k out.includes) ra rb
  exact ⟨t,ptr,k,a,b,jobs,m,n,work,ps,go,out,stack,ra,attach,rb,live,cert,paid⟩

end Atlas

end DCH.Unified.Merger.SiteWorklist

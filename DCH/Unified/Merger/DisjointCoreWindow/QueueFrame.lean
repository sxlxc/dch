module
public import DCH.Unified.Merger.DisjointCoreWindow.PacketWindow
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath WindowQueue Scrubbing

variable {x : Data} {v t : Store R_win 10} {f h g saved : Heap} {zs : List SiteData}
  {r : ℕ} {b flip : Bool} {a : Anchors} {lo hi : Loc}

theorem WindowQueue.Linked.fixed (log : Linked h g (zs.map SiteData.addr)) (rows : Rows g zs)
    {i : ℕ} {row : Row} (rd : h.lookup i = some row) {p : Option ℕ}
    (ptr : row 6 = optPtr p) : g.lookup i = some row := by
  refine (log.away i ?_).trans rd
  intro m
  obtain ⟨_,after⟩ := log.rows _ m _ rd
  obtain ⟨z,l,u,w,lk⟩ := rows.read m
  have eq := congrFun (Option.some.inj (after.symm.trans lk)) 6
  change row 6 = z.flags at eq
  rw [ptr] at eq
  cases p <;> simp [optPtr,SiteData.flags] at eq

theorem QueueFrame.move (frame : QueueFrame x r b flip a lo hi v h saved)
    (log : Linked h g (zs.map SiteData.addr)) (rows : Rows g zs)
    (keep : ArchivePath.keep (windowBank v) (windowBank t)) :
    QueueFrame x r b flip a lo hi t g saved := by
  have sel := keep_selected keep
  have ext (ss) : exterior t ss = exterior v ss := by simp [exterior,sel]
  have ids : exteriorIds t x = exteriorIds v x := by funext d;simp only [exteriorIds,ext]
  have words : sitePorts.map (windowBank t).reg = sitePorts.map (windowBank v).reg :=
    List.map_congr_left fun i m => keep i (ports_safe i m)
  constructor
  · rw [ids]
    exact log.fixed rows frame.header (p:=((x.cuts false).map Cut.addr).head?) rfl
  · obtain ⟨tab,idx⟩ := frame.indices
    refine ⟨tab,?_,?_,?_⟩
    · intro d c m
      obtain ⟨l,r⟩ := idx.points d c m
      exact ⟨log.fixed rows l (p:=none) rfl,log.fixed rows r (p:=none) rfl⟩
    · intro d u m ne
      obtain ⟨w,eq,lk,origin,hits⟩ := idx.incident d u m ne
      rw [ext,ext]
      exact ⟨w,eq,log.fixed rows lk (p:=w.hitSites 0) rfl,origin,hits⟩
    intro d c m
    obtain ⟨before,tail,lk,hits⟩ := idx.shortcut d c m
    have same : omitSite t = omitSite v := by funext q;cases q <;> simp [omitSite,sel]
    have eq : scrubCut t c = scrubCut v c := by rw [scrubCut,scrubCut,omitHits,omitHits,same]
    rw [eq,ext]
    exact ⟨before,tail,log.fixed rows lk (p:=(scrubCut v c).hitSites 3) rfl,hits⟩
  obtain ⟨es,params,A,B,tape,pad,cert,cov⟩ := frame.tape
  have head : (mainBank t).reg 19 = (mainBank v).reg 19 := keep 19 (by decide)
  refine ⟨es,params,A,B,by rw [head];exact tape,pad,cert,?_⟩
  intro view old left right
  rw [words];exact cov view old left right

theorem Queued.finalFrame (q : Queued x r b flip a lo hi v t f zs) :
    ∃ core saved, Split t.heap core (saved ∪ f) ∧ saved.Disjoint f ∧
      Rows core zs ∧ Chains core (exteriorIds t x) ∧ QueueFrame x r b flip a lo hi t core saved := by
  obtain ⟨_,g,s,_,part,dis,log,rows,chains,frame⟩ := q.frame
  have ids : exteriorIds t x = exteriorIds v x := by
    funext d
    simp only [exteriorIds,exterior,keep_selected q.keep]
  exact ⟨g,s,part,dis,rows,ids ▸ chains,frame.move log rows q.keep⟩

end DCH.Unified.Merger.DisjointCoreWindow

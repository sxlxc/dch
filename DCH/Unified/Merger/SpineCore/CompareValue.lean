module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.SpineCore.CompareHeap
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Init
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Compare
open DisjointCoreCreate.Bridge
variable {x : Data} {base g h f k : Heap} {r : ℕ} {tab : IncidentTable}
  {v p q : Loc} {d : Bool} {t : Params} {A I : Inputs} {b : BoundRec} {z : SiteData}

def Supported (x : Data) (w : Args) := x.hitPoint w.a ∧ x.hitPoint w.b ∧
  x.hitPoint w.q ∧ ∀ a ∈ w.r, x.hitPoint a

def place {S T : Finset Point} {H : Finset Shortcut} (high useExit : Bool)
    (e : SiteEnd S T H) := if useExit then (if high then e.toLeft else e.toRight) else e.point

theorem eval_inj (cert : BareCertificate t A x) (pad : TieBookWrapper.Padded I A)
    (m : p ∈ x.all) (n : q ∈ x.all) (eq : p.eval t = q.eval t) : p = q := by
  have nd (b) : ((x.lane b).map (Loc.eval t)).Nodup := by
    rw [(cert.directions b).source,pad.legal.side_canonical]
    exact (upperChain_increasing _).imp (fun _ h => by subst_vars;exact lt_irrefl _ ‹_›)
  have all : (x.all.map (Loc.eval t)).Nodup := by
    rw [Data.all,List.map_append,List.nodup_append]
    refine ⟨nd _,nd _,?_⟩
    rw [(cert.directions false).source,(cert.directions true).source]
    exact fun a h b k e => Finset.disjoint_left.mp pad.apart
      (List.mem_toFinset.mpr h) (List.mem_toFinset.mpr (e.symm ▸ k))
  exact List.inj_on_of_nodup_map all m n eq

theorem arguments (ac : Access x k) (cert : BareCertificate t A x) (pad : TieBookWrapper.Padded I A)
    (mz : z ∈ x.both) (mb : b ∈ [z.lo,z.hi]) {high : Bool} (useExit : Bool)
    {H : Finset Shortcut} {e : SiteEnd (A.side d).toFinset (A.side (!d)).toFinset H}
    (match_ : b.matches t high e) :
    ∃ w, Supported x w ∧ Input k b high useExit w ∧ Value t w (place high useExit e) := by
  obtain ⟨_,mv,ray⟩ := ac.bound z mz b mb
  cases e with
  | selected c =>
    obtain ⟨kind,org,l,m,_,_,hit⟩ := match_
    cases useExit
    · exact ⟨_,⟨.inl mv,.inl mv,.inl mv,by simp⟩,
        .origin kind (ac.cache _ (.inl mv)),congrArg Prod.fst org.symm⟩
    obtain ⟨row,a,u,qa,rb⟩ := ray l m
    obtain ⟨p,hp,_⟩ := id hit
    exact ⟨_,⟨.inl a,.inl u,qa p hp,rb⟩,
      .exit kind l m row p hp (ac.cache _ (.inl a)) (ac.cache _ (.inl u))
        (ac.cache _ (qa _ hp)) (fun r n => ac.cache _ (rb r n)),value_exit hp hit⟩
  | equality c =>
    obtain ⟨kind,org,l,m,ab,on_⟩ := match_
    obtain ⟨row,a,u,_⟩ := ray l m
    obtain ⟨p,q,pair,ep,eq⟩ := from_adjacent
      ((cert.directions d).source.trans (pad.legal.side_canonical _)) c.edge
    have mp := inAll pair.mem.1
    have mq := inAll pair.mem.2
    have atEnd : b.vertex = if high then p else q := by
      apply eval_inj cert pad mv
      · cases high <;> assumption
      cases high <;> simp [org,ep,eq]
    refine ⟨⟨p,q,l.a,some l.b⟩,⟨.inl mp,.inl mq,.inl a,?_⟩,
      .meet kind l m row p q atEnd (ac.adj d p q pair high) (ac.cache _ (.inl mp))
        (ac.cache _ (.inl mq)) (ac.cache _ (.inl a)) (ac.cache _ (.inl u)),?_⟩
    · simpa using (show x.hitPoint l.b from .inl u)
    have gp : GeneralPosition ((A.side d).toFinset ∪ (A.side (!d)).toFinset : Finset Point) := by
      cases d
      · exact pad.general
      rw [Finset.union_comm];exact pad.general
    have dis : Disjoint (A.side d).toFinset (A.side (!d)).toFinset := by
      cases d
      · exact pad.apart
      exact pad.apart.symm
    have h : place high useExit (.equality c) = c.point := by cases high <;> cases useExit <;> rfl
    rw [h]
    dsimp only [Value]
    rw [ep,eq]
    exact equality_x gp dis c ab on_

end Compare

end DCH.Unified.Merger.SpineCore.Init

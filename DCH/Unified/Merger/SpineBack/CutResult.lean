module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.SpineBack.Cuts
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init
open TieBookWrapper (Heap Row Split Name Mem Micro Code)
open MergerBands
open scoped Classical

open Ends DisjointCoreCreate.Bridge

variable {x : Data} {base g h f k : Heap} {r : ℕ} {tab : IncidentTable}
  {τ : Params} {c : Columns} {I A : Inputs} {G : Finset Point} {u : Name} {d : Bool}

variable {w : Slice Loc} {a b : Loc} {cut : Cut}

def CutFrame (x : Data) (d : Bool) (vs : List Loc) (h : Heap) :=
  ∀ c ∈ x.cuts d, ∀ a b, DisjointCore.Bracket (x.lane d) c a b →
    ∀ row, h.lookup c.addr = some row →
      (¬Seen vs (enter c.addr) → row 8 = .ptr a.cache) ∧
      (¬Seen vs (leave c.addr) → row 9 = .ptr b.cache)

theorem liftPair (eq : x.lane d = w.full) (p : Consecutive w.mid a b) :
    Consecutive (x.lane d) a b := by
  obtain ⟨l,r,e⟩ := p
  exact ⟨w.pre++l,r++w.post,by simp [eq,Slice.full,e]⟩

theorem cutDone (live : ViewGraph x r base g tab) (logic : BareLogical x I G u) (dir : BareDirection τ A x d)
    (ok : A.Legal) (m : Mask g h (schedule x)) (eq : x.lane d = w.full)
    (fr : CutFrame x d w.mid h) (mc : cut ∈ x.cuts d) :
    ∃ a b, DisjointCore.Bracket (x.lane d) cut a b ∧
      ∃ row, (sweep h w.mid).lookup cut.addr = some row ∧
        row 8 = .ptr a.cache ∧ row 9 = .ptr b.cache := by
  obtain ⟨a,b,ma,mb,ca,cb,_,_,inside,run⟩ := dir.brackets cut mc
  have ord := sorted dir ok
  obtain ⟨_,first,ent⟩ := enter_of ord ma ca run inside
  obtain ⟨_,last,ext⟩ := leave_of ord mb cb run inside
  have br := stored_bracket logic first ent last ext mc
  obtain ⟨_,_,lk⟩ := viewCutRow live (TieBookWrapper.Split.mk Finmap.union_empty.symm
    (rows_disjoint_comm (TieBookWrapper.emptySep _))) mc
  obtain ⟨_,rd,_⟩ := m.read lk
  obtain ⟨q,atq,l,r⟩ := sweep_row rd w.mid
  obtain ⟨left,right⟩ := fr cut mc a b br _ rd
  refine ⟨a,b,br,q,atq,?_,?_⟩
  · rcases l with ⟨off,e⟩|⟨v,_,p,hit,e⟩
    · exact e.trans (left off)
    rw [enter_guard dir ok (liftPair eq p) hit ma run] at e
    exact e
  · rcases r with ⟨off,e⟩|⟨_,v,p,hit,e⟩
    · exact e.trans (right off)
    rw [leave_guard dir ok (liftPair eq p) hit mb run] at e
    exact e

theorem cutOff (graph : Graph x r base) (eq : x.lane d = w.full)
    {i : ℕ} (absent : i ∉ (x.cuts d).map Cut.addr) :
    (sweep h w.mid).lookup i = h.lookup i := by
  apply sweep_off
  intro v m e
  obtain ⟨k,mk,rfl⟩ := target graph (d:=d) (by simp [eq,Slice.full,m]) e
  exact absent (List.mem_map_of_mem mk)

def cutBoth := Banks.join cutCode cutCode 8
def cutInputs (vs : Bool → Slice Loc) :=
  (Banks.store (cutArgs (vs false).mid) (cutArgs (vs true).mid) ∅).reg
def cutCost (vs : Bool → Slice Loc) := 32*(vs false).mid.length+1+1+(32*(vs true).mid.length+1)

theorem cutsRun (live : ViewGraph x r base g tab) (logic : BareLogical x I G u) (m : Cross.Model τ A I x c)
    (mask : Mask g h (schedule x)) (sp : Split k h f) {vs : Bool → Slice Loc}
    (eq : ∀ d, x.lane d = (vs d).full)
    (plain : ∀ d, ∀ v ∈ (vs d).mid, ¬scalarTag g v.addr) (fr : ∀ d, CutFrame x d (vs d).mid h) :
    ∃ y j, cutBoth.Runs ⟨cutInputs vs,k⟩ y (cutCost vs) k.keys.card ∧ Split y.heap j f ∧
      Mask g j (schedule x) ∧ CutEndpoints x j ∧ ∀ i ∉ cuts x, j.lookup i = h.lookup i := by
  obtain ⟨y,go,p,a⟩ := cutRun live mask (s:=⟨cutArgs (vs false).mid,k⟩) sp
    (vs:=(vs false).mid) (pre:=(vs false).pre) (post:=(vs false).post) (eq false) (plain false) rfl rfl rfl
  obtain ⟨t,run,q,b⟩ := cutRun live a (s:=⟨cutArgs (vs true).mid,y.heap⟩) p
    (vs:=(vs true).mid) (pre:=(vs true).pre) (post:=(vs true).post) (eq true) (plain true) rfl rfl rfl
  have nd := (List.nodup_append.mp (List.nodup_append.mp
    (List.nodup_cons.mp live.graph.unique).2).1).2.1
  have un := (Cut.addr_sub _).nodup nd
  rw [List.map_append] at un
  have sep := (List.nodup_append.mp un).2.2
  refine ⟨_,_,(Banks.runs 8 go run).mono le_rfl (max_le le_rfl go.output_size),q,b,?_,?_⟩
  · intro d z n
    cases d
    · rw [cutOff live.graph (eq true) (fun hit => sep _ (List.mem_map_of_mem n) _ hit rfl)]
      exact cutDone live logic (m.cert.directions false) m.pad.legal mask (eq false) (fr false) n
    apply cutDone live logic (m.cert.directions true) m.pad.legal a (eq true) _ n
    intro v mv l r br row lk
    rw [cutOff live.graph (eq false) (fun hit => sep _ hit _ (List.mem_map_of_mem mv) rfl)] at lk
    exact fr true v mv l r br row lk
  intro i n
  rw [cuts,List.map_append,List.mem_append,not_or] at n
  exact (cutOff live.graph (eq true) n.2).trans (cutOff live.graph (eq false) n.1)

end DCH.Unified.Merger.SpineBack

module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.SpineBack.Window
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init
open TieBookWrapper (Heap Row Split Name Mem Micro Code)
open MergerBands
open scoped Classical

variable {x : Data} {base g h f k : Heap} {r : ℕ} {tab : IncidentTable}
  {τ : Params} {c : Columns} {I A : Inputs} {G : Finset Point} {u : Name} {d : Bool}
variable {w : Window}

open ArchivePath Extract

theorem permitsView (live : ViewGraph x r base g tab) (m : Cross.Model τ A I x c)
    (i : ℕ) (mem : i ∈ addresses x) : Site g (schedule x) (some i) := by
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mem
  have p := m.plain mz rfl
  obtain ⟨m',free⟩ := List.mem_filter.mp p
  have n := Data.mem_serial.mp m'
  have no : z.owner = none := by simpa using free
  have key : (⟨z.addr,7,8⟩ : Patch) ∈ (jobs x z.polarity .site).map Phase.site.patch :=
    List.mem_map.mpr ⟨siteEntry z,List.mem_map_of_mem n,by simp [siteEntry,no,Phase.patch]⟩
  have hit : (⟨z.addr,7,8⟩ : Patch) ∈ schedule x := by
    cases e : z.polarity <;> rw [e] at key <;> simp only [schedule,List.mem_append] <;> tauto
  have sub := (spine_scan x).sub mz
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp n
  have rd := ((live.graph.resident z.polarity).rows j hj).1
  rw [eq] at rd
  have lk := ViewPlacement.internal live.graph live.placed
    (.inr (List.mem_flatMap.mpr ⟨_,sub,List.mem_cons_self⟩)) rd
  rintro _ e
  obtain rfl := Option.some.inj e
  exact ⟨⟨by decide,⟨_,lk,rfl⟩,_,hit,rfl,.inl rfl⟩,⟨by decide,⟨_,lk,rfl⟩,_,hit,rfl,.inr rfl⟩⟩

theorem permits (live : LiveGraph x r base g tab) (m : Cross.Model τ A I x c)
    (i : ℕ) (mem : i ∈ addresses x) : Site g (schedule x) (some i) :=
  permitsView live.view m i mem

def firstCode := Banks.join (Banks.join spliceCode ownerCode 8) cutBoth (Fin.castAdd 16 8)
def Window.firstArgs (w : Window) :=
  let a := Banks.store (spliceArgs w.left w.fresh w.right) (ownerArgs w.band) ∅
  (Banks.store a.reg (cutInputs w.cuts) ∅).reg
def Window.firstCost (w : Window) := 11+1+(66*w.band.mid.length+1)+1+cutCost w.cuts

structure Published (x : Data) (tab : IncidentTable) (r : ℕ) (g h j : Heap) : Prop
    extends Pin.State x g j where
  header : j.lookup r = some (headerRow x)
  ends : CutEndpoints x j
  owners : Cross.Written x tab j
  kept : ∀ v ∈ x.all, j.lookup v.cache = h.lookup v.cache

theorem publishView (live : ViewGraph x r base g tab) (logic : BareLogical x I G u)
    (a : Ready x tab w I G r g h) (sp : Split k h f)
    (plain : ∀ d, ∀ v ∈ (w.cuts d).mid, ¬scalarTag g v.addr) :
    ∃ t j, firstCode.Runs ⟨w.firstArgs,k⟩ t w.firstCost k.keys.card ∧
      Split t.heap j f ∧ Published x tab r g h j := by
  obtain ⟨τ,m⟩ := (models_before logic).exists
  have eq : addresses x = w.left ++ (w.fresh ++ w.right) := by
    simp only [addresses,a.order,Slice.full,List.map_append,Window.left,Window.fresh,Window.right]
  obtain ⟨y,go,p,b⟩ := spliceRuns a.toMask sp (eq ▸ permitsView live m :
    ∀ i ∈ w.left ++ (w.fresh ++ w.right), Site g (schedule x) (some i))
  have links := ofLine (x:=x) (by rw [eq];exact spliceLine a.outer a.inner (eq ▸ unique live.origin.choose_spec.1) :
    line (splice h w.left w.fresh w.right) (addresses x))
  have chain := a.order.trans w.full.symm
  have off {i} (n : i ∉ addresses x) :=
    spliceOff (h:=h) (l:=w.left) (m:=w.fresh) (t:=w.right) (eq ▸ n : i ∉ _)
  obtain ⟨z,_,run,q,res,done_⟩ := ownerRun live logic m (s:=⟨ownerArgs w.band,y.heap⟩)
    (l:=w.band.pre) (zs:=w.band.mid) (post:=w.band.post) chain b p links rfl rfl rfl rfl (by
    intro o mo high none other
    rw [off (Cross.outside live.graph ⟨o,mo,rfl⟩).2.2.2]
    exact a.owners _ mo _ none other)
  obtain ⟨t,j,last,out,mask,ends,same⟩ := cutsRun live logic m res.toMask q a.lanes plain (by
    intro d cut mc l r br row rd
    have hit := List.mem_map_of_mem (f:=Cut.addr) (Cut.both mc)
    have ne : cut.addr ∉ addresses x := by
      rintro n
      obtain ⟨_,mz,e⟩ := List.mem_map.mp n
      exact (Ends.reserved live.graph).2 _ (e ▸ Pin.site_mem mz) hit
    rw [res.off _ (fun o => (Cross.outside live.graph o).2.2.1 hit),off ne] at rd
    exact a.ends d cut mc l r br row rd)
  have keep (v) (mv : v ∈ x.all) : j.lookup v.cache = h.lookup v.cache := by
    have far := Pin.away live.graph mv
    rw [same _ far.2.1,res.off _ (fun o => (Cross.outside live.graph o).2.1 (List.mem_map_of_mem mv))]
    apply off
    intro n
    obtain ⟨_,mz,e⟩ := List.mem_map.mp n
    exact far.2.2 (e ▸ Pin.site_mem mz)
  have one := Banks.runs 8 go run
  refine ⟨_,_,(Banks.runs (Fin.castAdd 16 8) one last).mono le_rfl
    (max_le (max_le le_rfl go.output_size) (run.output_size.trans go.output_size)),out,
    ⟨⟨mask,?_,fun v mv => by rw [keep v mv];exact a.caches v mv⟩,?_,ends,?_,keep⟩⟩
  · intro l v r e
    have mv : v ∈ spine x := by simp [e]
    rw [same _ ((Ends.reserved live.graph).2 _ (Pin.site_mem mv)),
      res.off _ (fun o => (Cross.outside live.graph o).2.2.2 (List.mem_map_of_mem mv))]
    exact links _ _ _ e
  · have n := root_out live.graph
    rw [both_eq] at n
    rw [same _ (Ends.reserved live.graph).1,res.off _ (fun o => (Cross.outside live.graph o).1 rfl),
      off (fun u => n (List.map_subset _ (spine_scan x).sub u)),a.header]
  intro o mo
  rw [same _ (Cross.outside live.graph ⟨o,mo,rfl⟩).2.2.1]
  exact done_ o mo

theorem publish (live : LiveGraph x r base g tab) (logic : BareLogical x I G u)
    (a : Ready x tab w I G r g h) (sp : Split k h f) :
    ∃ t j, firstCode.Runs ⟨w.firstArgs,k⟩ t w.firstCost k.keys.card ∧
      Split t.heap j f ∧ Published x tab r g h j := by
  apply publishView live.view logic a sp
  intro d v mv
  apply live.clear
  apply inAll (b:=d)
  rw [a.lanes]
  simp [Slice.full,mv]

end DCH.Unified.Merger.SpineBack

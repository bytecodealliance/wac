(component
  (import "item" (type $direct (sub resource)))
  (import "items" (instance $items (export "item" (type (sub resource)))))
  (alias export $items "item" (type $indirect))
  (import "loan" (func (param "direct" (borrow $direct)) (param "indirect" (borrow $indirect))))
  (import "consume" (func (param "direct" (own $direct)) (param "indirect" (own $indirect))))
)

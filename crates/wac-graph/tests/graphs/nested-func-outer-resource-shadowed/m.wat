(component
  (import "left" (instance $left (export "item" (type (sub resource)))))
  (alias export $left "item" (type $outer))
  (import "factory" (instance
    (export "item" (type $inner (sub resource)))
    (export "convert" (func (param "x" (borrow $outer)) (result (own $inner))))))
)
